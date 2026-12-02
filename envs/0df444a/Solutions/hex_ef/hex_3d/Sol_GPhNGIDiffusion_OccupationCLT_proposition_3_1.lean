-- Prove2me | solution 1 for GPhNGIDiffusion.OccupationCLT.proposition_3_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:25:17.324692+00:00
-- url     : https://prove2.me/submissions/b3319192-86f0-4d21-941d-8bb3e7b7ff67
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_de.hex_7b.Def_GPhNGIDiffusion_OccupationCLT_Diffusion
import Theorems.hex_ef.hex_4f.Thm_GPhNGIDiffusion_OccupationCLT_drift_lipschitz
import Theorems.hex_42.hex_9f.Thm_GPhNGIDiffusion_OccupationCLT_markov_property
import Theorems.hex_48.hex_69.Thm_GPhNGIDiffusion_OccupationCLT_solution_adapted
import Definitions.hex_49.hex_30.Def_GPhNGIDiffusion_OccupationCLT_Occupation
import Theorems.hex_b9.hex_00.Thm_GPhNGIDiffusion_OccupationCLT_exp_ergodicity
import Theorems.hex_c4.hex_92.Thm_GPhNGIDiffusion_OccupationCLT_lemma_A_1_moments
import Theorems.hex_42.hex_18.Thm_GPhNGIDiffusion_OccupationCLT_law_density_bound
import Theorems.hex_90.hex_f3.Thm_GPhNGIDiffusion_OccupationCLT_semigroup_gradient_bound


open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.IM4

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Integral Grönwall. -/
lemma gronwall_int {u α : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hu : Continuous u)
    (hα : MonotoneOn α (Set.Ici 0))
    (h : ∀ t, 0 ≤ t → u t ≤ α t + L * ∫ s in (0:ℝ)..t, u s)
    (T : ℝ) (hT : 0 ≤ T) : u T ≤ α T * Real.exp (L * T) := by
  set f : ℝ → ℝ := fun t => α T + L * ∫ s in (0:ℝ)..t, u s with hf
  have hderiv : ∀ t, HasDerivAt f (L * u t) t := by
    intro t
    have := intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable 0 t)
      (hu.stronglyMeasurableAtFilter _ _) hu.continuousAt
    exact (this.const_mul L).const_add _
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hderiv t).continuousAt
  have key := le_gronwallBound_of_liminf_deriv_right_le (f := f) (f' := fun t => L * u t)
    (δ := α T) (K := L) (ε := 0) (a := 0) (b := T) hfc.continuousOn
    (fun x _ r hr => (hderiv x).hasDerivWithinAt.liminf_right_slope_le hr)
    (by simp [hf]) (by
      intro x hx
      have h1 := h x hx.1
      have h2 : α x ≤ α T := hα hx.1 hT hx.2.le
      simp only [hf, add_zero]
      nlinarith [mul_le_mul_of_nonneg_left (show u x ≤ α T + L * ∫ s in (0:ℝ)..x, u s by linarith) hL])
    T ⟨hT, le_rfl⟩
  rw [sub_zero, gronwallBound_ε0] at key
  have := h T hT
  simp only [hf] at key
  linarith

lemma Cop_nonneg (M : Model d) : 0 ≤ M.Cop := by unfold Model.Cop; positivity

/-- The solution flow is Lipschitz in the initial condition: `|X^x_t − X^y_t| ≤ |x−y| e^{C_op t}`. -/
lemma flow_lip (M : Model d) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hsol : IsSolution M.g M.σ B X) (x y : E d) (ω : Ω) (T : ℝ) (hT : 0 ≤ T) :
    ‖X x T.toNNReal ω - X y T.toNNReal ω‖ ≤ ‖x - y‖ * Real.exp (M.Cop * T) := by
  have hlip := (drift_lipschitz M).1
  have hL := Cop_nonneg M
  set u : ℝ → ℝ := fun s => ‖X x s.toNNReal ω - X y s.toNNReal ω‖ with hu
  have hcx : Continuous fun s : ℝ => X x s.toNNReal ω := (hsol x ω).1.comp continuous_real_toNNReal
  have hcy : Continuous fun s : ℝ => X y s.toNNReal ω := (hsol y ω).1.comp continuous_real_toNNReal
  have huc : Continuous u := continuous_norm.comp (hcx.sub hcy)
  have hgc : Continuous M.g := hlip.continuous
  refine gronwall_int (α := fun _ => ‖x - y‖) hL huc (fun _ _ _ _ _ => le_rfl) ?_ T hT
  intro s hs
  have hsx := (hsol x ω).2 s.toNNReal
  have hsy := (hsol y ω).2 s.toNNReal
  rw [Real.coe_toNNReal s hs] at hsx hsy
  have hix : IntervalIntegrable (fun r : ℝ => M.g (X x r.toNNReal ω)) volume 0 s :=
    (hgc.comp hcx).intervalIntegrable _ _
  have hiy : IntervalIntegrable (fun r : ℝ => M.g (X y r.toNNReal ω)) volume 0 s :=
    (hgc.comp hcy).intervalIntegrable _ _
  have hdiff : X x s.toNNReal ω - X y s.toNNReal ω = (x - y) +
      ∫ r in (0 : ℝ)..s, (M.g (X x r.toNNReal ω) - M.g (X y r.toNNReal ω)) := by
    rw [hsx, hsy, intervalIntegral.integral_sub hix hiy]; abel
  have hbound : ‖∫ r in (0 : ℝ)..s, (M.g (X x r.toNNReal ω) - M.g (X y r.toNNReal ω))‖ ≤
      M.Cop * ∫ r in (0 : ℝ)..s, u r := by
    refine (intervalIntegral.norm_integral_le_integral_norm hs).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hs
      ((continuous_norm.comp ((hgc.comp hcx).sub (hgc.comp hcy))).intervalIntegrable _ _)
      ((continuous_const.mul huc).intervalIntegrable _ _) fun r _ => ?_
    have := hlip.norm_sub_le (X x r.toNNReal ω) (X y r.toNNReal ω)
    rwa [Real.coe_toNNReal _ hL] at this
  show u s ≤ ‖x - y‖ + M.Cop * ∫ r in (0 : ℝ)..s, u r
  simp only [hu]
  rw [hdiff]
  exact (norm_add_le _ _).trans (by linarith)

lemma flow_cont (M : Model d) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hsol : IsSolution M.g M.σ B X) (t : ℝ≥0) (ω : Ω) : Continuous fun x => X x t ω := by
  have h : ∀ x y, dist (X x t ω) (X y t ω) ≤ (Real.exp (M.Cop * t)).toNNReal * dist x y := by
    intro x y
    have := flow_lip M B X hsol x y ω t t.2
    rw [Real.toNNReal_coe] at this
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.exp_pos _).le]
    linarith
  exact (LipschitzWith.of_dist_le_mul h).continuous

lemma joint_meas (M : Model d) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hsol : IsSolution M.g M.σ B X) (hXm : ∀ x s, Measurable (X x s)) (t : ℝ≥0) :
    Measurable (fun p : E d × Ω => X p.1 t p.2) := by
  have h := measurable_uncurry_of_continuous_of_measurable (u := fun x ω => X x t ω)
    (fun ω => flow_cont M B X hsol t ω) (fun x => hXm x t)
  exact h

/-- Function-level invariance: `∫ E h(X^y_t) μ(dy) = ∫ h dμ` for measurable `h ≥ 0`. -/
lemma invariant_lintegral (P : Measure Ω) [IsProbabilityMeasure P] (X : E d → ℝ≥0 → Ω → E d)
    (t : ℝ≥0) (hjoint : Measurable (fun p : E d × Ω => X p.1 t p.2))
    (μ : Measure (E d)) (hμ : IsInvariant P X μ) (h : E d → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ y, ∫⁻ ω, h (X y t ω) ∂P ∂μ = ∫⁻ y, h y ∂μ := by
  have hXm : ∀ y, Measurable (X y t) := fun y => hjoint.comp measurable_prodMk_left
  set κ : E d → Measure (E d) := fun y => P.map (X y t) with hκdef
  have hκ : Measurable κ := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have hS : MeasurableSet {p : E d × Ω | X p.1 t p.2 ∈ A} := hjoint hA
    have h1 : Measurable fun y => P (Prod.mk y ⁻¹' {p : E d × Ω | X p.1 t p.2 ∈ A}) :=
      measurable_measure_prodMk_left hS
    have h2 : (fun y => κ y A) = fun y => P (Prod.mk y ⁻¹' {p : E d × Ω | X p.1 t p.2 ∈ A}) := by
      funext y
      simp only [hκdef]
      rw [Measure.map_apply (hXm y) hA]
      rfl
    rw [h2]; exact h1
  have hbind : μ.bind κ = μ := by
    ext A hA
    rw [Measure.bind_apply hA hκ.aemeasurable]
    simp only [hκdef]
    simp_rw [Measure.map_apply (hXm _) hA]
    exact hμ t A hA
  calc ∫⁻ y, ∫⁻ ω, h (X y t ω) ∂P ∂μ = ∫⁻ y, ∫⁻ z, h z ∂(κ y) ∂μ := by
        refine lintegral_congr fun y => ?_
        simp only [hκdef]
        rw [lintegral_map hh (hXm y)]
    _ = ∫⁻ z, h z ∂(μ.bind κ) := (Measure.lintegral_bind hκ.aemeasurable hh.aemeasurable).symm
    _ = ∫⁻ y, h y ∂μ := by rw [hbind]

end GPhNGIDiffusion.OccupationCLT.IM4


open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.EE

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

lemma X_meas (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsDiffusion M P B X) (x : E d) (t : ℝ≥0) : Measurable (X x t) :=
  (solution_adapted M.g M.Cop.toNNReal (drift_lipschitz M).1 M.σ B hX.2.1.1 X hX.2.2 x).2.1 t

lemma sg_meas (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsDiffusion M P B X) (φ : E d → ℝ) (hφ : Measurable φ) (hb : ∀ y, |φ y| ≤ 1)
    (t : ℝ≥0) : Measurable (semigroup P X t φ) :=
  (markov_property M P B X hX φ hφ ⟨1, hb⟩ 0 0 t (fun _ => 1) measurable_const
    ⟨1, fun _ => by simp⟩).1

/-- Semigroup property `P_{t+s} φ = P_t (P_s φ)`. -/
lemma sg_add (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsDiffusion M P B X) (φ : E d → ℝ) (hφ : Measurable φ) (hb : ∀ y, |φ y| ≤ 1)
    (x : E d) (t s : ℝ≥0) :
    semigroup P X (t + s) φ x = semigroup P X t (semigroup P X s φ) x := by
  have h := (markov_property M P B X hX φ hφ ⟨1, hb⟩ x t s (fun _ => 1) measurable_const
    ⟨1, fun _ => by simp⟩).2
  simp only [one_mul] at h
  exact h

lemma sg_bound (P : Measure Ω) [IsProbabilityMeasure P] (X : E d → ℝ≥0 → Ω → E d)
    (φ : E d → ℝ) (hb : ∀ y, |φ y| ≤ 1) (t : ℝ≥0) (x : E d) : |semigroup P X t φ x| ≤ 1 := by
  unfold semigroup
  have := norm_integral_le_of_norm_le_const (μ := P) (f := fun ω => φ (X x t ω)) (C := 1)
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb _)
  simpa [Real.norm_eq_abs] using this

lemma sg_smul (P : Measure Ω) (X : E d → ℝ≥0 → Ω → E d) (φ : E d → ℝ) (K : ℝ) (t : ℝ≥0)
    (x : E d) : semigroup P X t (fun y => K * φ y) x = K * semigroup P X t φ x := by
  unfold semigroup; rw [integral_const_mul]

/-- Invariance at the level of bounded functions: `∫ P_t φ dμ = ∫ φ dμ`. -/
lemma inv_integral (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d)
    (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X) (μ : Measure (E d))
    [IsProbabilityMeasure μ] (hμ : IsInvariant P X μ) (φ : E d → ℝ) (hφ : Measurable φ)
    (hb : ∀ y, |φ y| ≤ 1) (t : ℝ≥0) :
    ∫ y, semigroup P X t φ y ∂μ = ∫ y, φ y ∂μ := by
  have hP : IsProbabilityMeasure P := hX.1
  have hXm : ∀ y s, Measurable (X y s) := fun y s => X_meas M P B X hX y s
  have hj := IM4.joint_meas M B X hX.2.2 hXm t
  set ψ : E d → ℝ := fun y => φ y + 1 with hψ
  have hψ0 : ∀ y, 0 ≤ ψ y := fun y => by have := (abs_le.1 (hb y)).1; simp only [hψ]; linarith
  have hψm : Measurable ψ := hφ.add measurable_const
  have hψb : ∀ y, ψ y ≤ 2 := fun y => by have := (abs_le.1 (hb y)).2; simp only [hψ]; linarith
  have hinv := IM4.invariant_lintegral P X t hj μ hμ (fun y => ENNReal.ofReal (ψ y))
    (ENNReal.measurable_ofReal.comp hψm)
  have hint : ∀ y, Integrable (fun ω => ψ (X y t ω)) P := fun y =>
    Integrable.of_bound (hψm.comp (hXm y t)).aestronglyMeasurable 2
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hψ0 _)]; exact hψb _)
  have hinner : ∀ y, ∫⁻ ω, ENNReal.ofReal (ψ (X y t ω)) ∂P =
      ENNReal.ofReal (semigroup P X t ψ y) := fun y =>
    (ofReal_integral_eq_lintegral_ofReal (hint y) (Eventually.of_forall fun ω => hψ0 _)).symm
  simp_rw [hinner] at hinv
  have hSψ : ∀ y, semigroup P X t ψ y = semigroup P X t φ y + 1 := by
    intro y; unfold semigroup
    have hφi : Integrable (fun ω => φ (X y t ω)) P := by
      have := (hint y).sub (integrable_const (1 : ℝ))
      refine this.congr (Eventually.of_forall fun ω => ?_)
      simp [hψ]
    simp only [hψ]; rw [integral_add hφi (integrable_const 1)]; simp
  have hSm := sg_meas M P B X hX φ hφ hb t
  have hSb := sg_bound P X φ hb t
  have hSψ0 : ∀ y, 0 ≤ semigroup P X t ψ y := fun y => by
    rw [hSψ]; have := (abs_le.1 (hSb y)).1; linarith
  have hiS : Integrable (fun y => semigroup P X t ψ y) μ :=
    Integrable.of_bound (by
      have : Measurable (fun y => semigroup P X t ψ y) := by
        simp_rw [hSψ]; exact hSm.add measurable_const
      exact this.aestronglyMeasurable) 2
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hSψ0 y), hSψ]
        have := (abs_le.1 (hSb y)).2; linarith)
  have hiψ : Integrable ψ μ := Integrable.of_bound hψm.aestronglyMeasurable 2
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hψ0 y)]; exact hψb y)
  rw [← ofReal_integral_eq_lintegral_ofReal hiS (Eventually.of_forall hSψ0),
    ← ofReal_integral_eq_lintegral_ofReal hiψ (Eventually.of_forall hψ0)] at hinv
  have heq := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hSψ0) (integral_nonneg hψ0)).1 hinv
  have hφμ : Integrable φ μ := Integrable.of_bound hφ.aestronglyMeasurable 1
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hb y)
  have hSμ : Integrable (semigroup P X t φ) μ := Integrable.of_bound hSm.aestronglyMeasurable 1
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hSb y)
  simp_rw [hSψ] at heq
  simp only [hψ] at heq
  rw [integral_add hSμ (integrable_const 1), integral_add hφμ (integrable_const 1)] at heq
  linarith

end GPhNGIDiffusion.OccupationCLT.EE


open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.L32

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The flow is jointly continuous in `(x, t)`. -/
lemma flow_cont2 (M : Model d) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hsol : IsSolution M.g M.σ B X) (ω : Ω) :
    Continuous (fun p : E d × ℝ≥0 => X p.1 p.2 ω) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨y, s⟩
  have hopen : IsOpen ((Set.univ : Set (E d)) ×ˢ Set.Iio (s + 1)) := isOpen_univ.prod isOpen_Iio
  have hmem : (y, s) ∈ (Set.univ : Set (E d)) ×ˢ Set.Iio (s + 1) :=
    Set.mk_mem_prod trivial (lt_add_one s)
  refine ContinuousOn.continuousAt ?_ (hopen.mem_nhds hmem)
  refine continuousOn_prod_of_continuousOn_lipschitzOnWith (fun p : E d × ℝ≥0 => X p.1 p.2 ω)
    (Real.exp (M.Cop * (s + 1))).toNNReal (fun a _ => ((hsol a ω).1).continuousOn) ?_
  intro b hb
  refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun x z => ?_)
  have := IM4.flow_lip M B X hsol x z ω b b.2
  rw [Real.toNNReal_coe] at this
  simp only
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.exp_pos _).le]
  have hb' : (b : ℝ) ≤ (s : ℝ) + 1 := by
    have : b < s + 1 := hb
    exact_mod_cast this.le
  have hexp : Real.exp (M.Cop * b) ≤ Real.exp (M.Cop * (s + 1)) := by
    apply Real.exp_le_exp.2
    have := IM4.Cop_nonneg M
    push_cast
    nlinarith
  calc ‖X x b ω - X z b ω‖ ≤ ‖x - z‖ * Real.exp (M.Cop * b) := this
    _ ≤ ‖x - z‖ * Real.exp (M.Cop * (s + 1)) :=
        mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
    _ = Real.exp (M.Cop * ↑(s + 1)) * ‖x - z‖ := by push_cast; ring

/-- Joint measurability of `(x, t, ω) ↦ X^x_t(ω)`. -/
lemma joint_meas2 (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d)
    (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X) :
    Measurable (fun p : (E d × ℝ≥0) × Ω => X p.1.1 p.1.2 p.2) := by
  have h := measurable_uncurry_of_continuous_of_measurable
    (u := fun (q : E d × ℝ≥0) (ω : Ω) => X q.1 q.2 ω)
    (fun ω => flow_cont2 M B X hX.2.2 ω) (fun q => EE.X_meas M P B X hX q.1 q.2)
  exact h

/-- Joint measurability of `(x, t, ω) ↦ X^x_{t⁺}(ω)` with real time. -/
lemma joint_meas3 (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d)
    (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X) :
    Measurable (fun p : (E d × ℝ) × Ω => X p.1.1 p.1.2.toNNReal p.2) := by
  have h := joint_meas2 M P B X hX
  have hm : Measurable (fun p : (E d × ℝ) × Ω => ((p.1.1, p.1.2.toNNReal), p.2)) := by
    refine Measurable.prodMk (Measurable.prodMk ?_ ?_) measurable_snd
    · exact measurable_fst.fst
    · exact measurable_real_toNNReal.comp measurable_fst.snd
  exact h.comp hm

/-- `(y, s) ↦ P_{s⁺} h(y)` is strongly measurable. -/
lemma sg_joint_sm (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d)
    (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X) (h : E d → ℝ) (hh : Measurable h) :
    StronglyMeasurable (fun q : E d × ℝ => semigroup P X q.2.toNNReal h q.1) := by
  have hP : IsProbabilityMeasure P := hX.1
  have hF : StronglyMeasurable (fun p : (E d × ℝ) × Ω => h (X p.1.1 p.1.2.toNNReal p.2)) :=
    (hh.comp (joint_meas3 M P B X hX)).stronglyMeasurable
  exact hF.integral_prod_right'

/-- Exponential decay bound in real time. -/
lemma decay (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d)
    (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ μ : Measure (E d), IsProbabilityMeasure μ →
      IsInvariant P X μ → ∀ (h : E d → ℝ), Measurable h → ∀ K : ℝ, (∀ y, |h y| ≤ K) →
      ∀ (y : E d) (s : ℝ), 0 ≤ s →
        |semigroup P X s.toNNReal h y - ∫ z, h z ∂μ| ≤
          C * K * (1 + ‖y‖ ^ 2) * Real.exp (-(c * s)) := by
  obtain ⟨C, c, hC, hc, H⟩ := exp_ergodicity M P B X hX
  refine ⟨C, c, hC, hc, fun μ hμp hμ h hh K hK y s hs => ?_⟩
  have := H μ hμp hμ h hh K hK y s.toNNReal
  rwa [Real.coe_toNNReal _ hs] at this

/-- Second moment of `X^x_t` is integrable. -/
lemma sq_integrable (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d)
    (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X) (x : E d) (t : ℝ≥0) :
    Integrable (fun ω => ‖X x t ω‖ ^ 2) P := by
  obtain ⟨V, hV, a, A, Bc, Cg, c₁, ha, hc₁, hbd, -, hmom⟩ := lemma_A_1_moments M P B X hX
  obtain ⟨k₁, -, -, hEV, -⟩ := hmom 1 le_rfl
  have hi := (hEV x t).1
  simp only [pow_one] at hi
  have hXm := EE.X_meas M P B X hX x t
  refine (hi.div_const a).mono' ((continuous_norm.pow 2).measurable.comp hXm).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), le_div_iff₀ ha]
  have := (hbd (X x t ω)).1
  linarith

end GPhNGIDiffusion.OccupationCLT.L32


open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.P31

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

lemma ess_bound (h : E d → ℝ) (hb : ∃ K : ℝ, ∀ y, |h y| ≤ K) :
    0 ≤ supNorm h ∧ ∀ᵐ y ∂(volume : Measure (E d)), |h y| ≤ supNorm h := by
  obtain ⟨K, hK⟩ := hb
  have hfin : eLpNormEssSup h volume ≠ ∞ :=
    (eLpNormEssSup_lt_top_of_ae_bound (C := K) (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]; exact hK y)).ne
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f := h) (μ := volume)] with y hy
  have h1 := ENNReal.toReal_mono hfin hy
  rwa [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at h1

/-- Clamp of `h` to `[-S, S]`. -/
def clamp (h : E d → ℝ) (S : ℝ) : E d → ℝ := fun y => max (-S) (min S (h y))

lemma clamp_meas (h : E d → ℝ) (hh : Measurable h) (S : ℝ) : Measurable (clamp h S) :=
  measurable_const.max (measurable_const.min hh)

lemma clamp_bound (h : E d → ℝ) (S : ℝ) (hS : 0 ≤ S) (y : E d) : |clamp h S y| ≤ S := by
  unfold clamp
  rw [abs_le]; constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

lemma clamp_eq (h : E d → ℝ) (S : ℝ) (y : E d) (hy : |h y| ≤ S) : clamp h S y = h y := by
  unfold clamp
  rw [abs_le] at hy
  rw [min_eq_right hy.2, max_eq_right hy.1]

/-- The invariant measure is absolutely continuous. -/
lemma mu_ac (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsDiffusion M P B X) (μ : Measure (E d)) (hμ : IsInvariant P X μ) :
    μ ≪ volume := by
  obtain ⟨C, hC, hden⟩ := law_density_bound M P B X hX 1 one_pos
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  rw [← hμ 1 A hA]
  have : ∀ x, P (X x 1 ⁻¹' A) = 0 := fun x => by
    have h1 := hden x A hA
    rw [h0, mul_zero, ← Measure.map_apply (EE.X_meas M P B X hX x 1) hA] at *
    exact le_antisymm h1 zero_le
  simp [this]

lemma sg_congr (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsDiffusion M P B X) (h₁ h₂ : E d → ℝ) (hm₁ : Measurable h₁) (hm₂ : Measurable h₂)
    (he : h₁ =ᵐ[volume] h₂) (t : ℝ≥0) (ht : 0 < t) (x : E d) :
    semigroup P X t h₁ x = semigroup P X t h₂ x := by
  obtain ⟨C, hC, hden⟩ := law_density_bound M P B X hX t ht
  have hXm := EE.X_meas M P B X hX x t
  have hac : P.map (X x t) ≪ volume := Measure.AbsolutelyContinuous.mk fun A hA h0 => by
    have := hden x A hA
    rw [h0, mul_zero] at this
    exact le_antisymm this zero_le
  unfold semigroup
  rw [← integral_map hXm.aemeasurable hm₁.aestronglyMeasurable,
    ← integral_map hXm.aemeasurable hm₂.aestronglyMeasurable]
  exact integral_congr_ae (hac.ae_le he)

lemma stein_congr (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d)
    (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X) (μ : Measure (E d))
    (hμ : IsInvariant P X μ) (h₁ h₂ : E d → ℝ) (hm₁ : Measurable h₁) (hm₂ : Measurable h₂)
    (he : h₁ =ᵐ[volume] h₂) : steinSol P X μ h₁ = steinSol P X μ h₂ := by
  funext x
  unfold steinSol
  have hmu : ∫ y, h₁ y ∂μ = ∫ y, h₂ y ∂μ :=
    integral_congr_ae ((mu_ac M P B X hX μ hμ).ae_le he)
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  rw [hmu, sg_congr M P B X hX h₁ h₂ hm₁ hm₂ he t.toNNReal (Real.toNNReal_pos.2 ht) x]


/-- Slopes along `1/(n+1)` converge to the directional derivative. -/
lemma slope_tendsto (f : E d → ℝ) (f' : E d →L[ℝ] ℝ) (x v : E d) (hf : HasFDerivAt f f' x) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (f (x + ((n : ℝ) + 1)⁻¹ • v) - f x)) atTop
      (𝓝 (f' v)) := by
  have hline : HasDerivAt (fun r : ℝ => f (x + r • v)) (f' v) 0 := by
    have h1 : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
    have h2 : HasFDerivAt f f' (x + (0:ℝ) • v) := by simpa using hf
    exact h2.comp_hasDerivAt (0:ℝ) h1
  have hs := hline.tendsto_slope_zero
  have hseq : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    · simp only [mem_compl_iff, mem_singleton_iff, inv_eq_zero]; positivity
  have := hs.comp hseq
  refine this.congr (fun n => ?_)
  simp only [Function.comp_apply, zero_add, smul_eq_mul, inv_inv, zero_smul, add_zero]

/-- Expansion of a functional in the coordinate basis. -/
lemma clm_expand (L : E d →L[ℝ] ℝ) :
    L = ∑ i : Fin d, L (EuclideanSpace.single i 1) • (EuclideanSpace.proj i : E d →L[ℝ] ℝ) := by
  ext v
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul',
    Pi.smul_apply, smul_eq_mul]
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul, smul_eq_mul, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, mul_comm]
  rfl


/-- Differentiability of the Stein solution and the two bounds, for a function bounded by `S`. -/
lemma stein_bounded (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d)
    (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X) (μ : Measure (E d))
    [IsProbabilityMeasure μ] (hμ : IsInvariant P X μ)
    (C₁ c₁ : ℝ) (hC₁ : 0 < C₁) (hc₁ : 0 < c₁)
    (hgb : ∀ h : E d → ℝ, Measurable h → ∀ K : ℝ, (∀ y, |h y| ≤ K) →
      ∀ t : ℝ≥0, 0 < t → Differentiable ℝ (semigroup P X t h) ∧
        ∀ x : E d, ‖fderiv ℝ (semigroup P X t h) x‖ ≤
          C₁ * K * (1 + ‖x‖ ^ 2) * (t : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(c₁ * t)))
    (C₂ c₂ : ℝ) (hC₂ : 0 < C₂) (hc₂ : 0 < c₂)
    (hee : ∀ (h : E d → ℝ), Measurable h → ∀ K : ℝ, (∀ y, |h y| ≤ K) →
      ∀ (x : E d) (t : ℝ≥0),
        |semigroup P X t h x - ∫ y, h y ∂μ| ≤ C₂ * K * (1 + ‖x‖ ^ 2) * Real.exp (-(c₂ * t)))
    (k : E d → ℝ) (hk : Measurable k) (S : ℝ) (hS : 0 ≤ S) (hkb : ∀ y, |k y| ≤ S) (x₀ : E d) :
    HasFDerivAt (steinSol P X μ k)
      (-∫ t in Ioi (0:ℝ), fderiv ℝ (fun z => semigroup P X t.toNNReal k z - ∫ y, k y ∂μ) x₀) x₀ ∧
    ‖∫ t in Ioi (0:ℝ), fderiv ℝ (fun z => semigroup P X t.toNNReal k z - ∫ y, k y ∂μ) x₀‖ ≤
      C₁ * S * (1 + ‖x₀‖ ^ 2) * ∫ t in Ioi (0:ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-(c₁ * t)) ∧
    |steinSol P X μ k x₀| ≤
      C₂ * S * (1 + ‖x₀‖ ^ 2) * ∫ t in Ioi (0:ℝ), Real.exp (-(c₂ * t)) := by
  set m := ∫ y, k y ∂μ with hm
  set F : E d → ℝ → ℝ := fun z t => semigroup P X t.toNNReal k z - m with hF
  set ν : Measure ℝ := volume.restrict (Ioi (0:ℝ)) with hν
  have hI₁ : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * Real.exp (-(c₁ * t))) (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := -(1/2 : ℝ)) (p := 1) (b := c₁)
      (by norm_num) one_pos hc₁
    refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [Real.rpow_one, neg_mul]
  have hI₂ : IntegrableOn (fun t : ℝ => Real.exp (-(c₂ * t))) (Ioi 0) := by
    have := exp_neg_integrableOn_Ioi 0 hc₂
    refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [neg_mul]
  have hjm : ∀ z, Measurable (fun t : ℝ => F z t) := fun z =>
    ((L32.sg_joint_sm M P B X hX k hk).measurable.comp
      (measurable_const.prodMk measurable_id)).sub_const m
  have hdiff : ∀ t : ℝ, 0 < t → ∀ z, DifferentiableAt ℝ (fun y => F y t) z := fun t ht z =>
    ((hgb k hk S hkb t.toNNReal (Real.toNNReal_pos.2 ht)).1 z).sub_const m
  have hfd : ∀ t : ℝ, 0 < t → ∀ z, fderiv ℝ (fun y => F y t) z =
      fderiv ℝ (semigroup P X t.toNNReal k) z := fun t ht z => fderiv_sub_const _
  -- measurability of the derivative
  have hF'm : AEStronglyMeasurable (fun t => fderiv ℝ (fun y => F y t) x₀) ν := by
    have hcoord : ∀ i : Fin d, AEMeasurable
        (fun t => fderiv ℝ (fun y => F y t) x₀ (EuclideanSpace.single i 1)) ν := by
      intro i
      refine aemeasurable_of_tendsto_metrizable_ae atTop
        (f := fun (n : ℕ) t => ((n : ℝ) + 1) *
          (F (x₀ + ((n : ℝ) + 1)⁻¹ • EuclideanSpace.single i 1) t - F x₀ t))
        (fun n => (measurable_const.mul ((hjm _).sub (hjm _))).aemeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact slope_tendsto (fun y => F y t) _ x₀ _ (hdiff t ht x₀).hasFDerivAt
    have e : (fun t => fderiv ℝ (fun y => F y t) x₀) = fun t => ∑ i : Fin d,
        fderiv ℝ (fun y => F y t) x₀ (EuclideanSpace.single i 1) •
          (EuclideanSpace.proj i : E d →L[ℝ] ℝ) := funext fun t => clm_expand _
    rw [e]
    refine AEMeasurable.aestronglyMeasurable ?_
    have := Finset.aemeasurable_sum (μ := ν) Finset.univ
      (fun i _ => (hcoord i).smul_const (EuclideanSpace.proj i : E d →L[ℝ] ℝ))
    convert this using 1
    funext t
    simp [Finset.sum_apply]
  -- bound
  set bnd : ℝ → ℝ := fun t => (C₁ * S * (1 + (‖x₀‖ + 1) ^ 2)) *
    (t ^ (-(1 / 2 : ℝ)) * Real.exp (-(c₁ * t))) with hbnd
  have hbound : ∀ᵐ t ∂ν, ∀ y ∈ Metric.ball x₀ 1, ‖fderiv ℝ (fun z => F z t) y‖ ≤ bnd t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht y hy
    have ht' : (0:ℝ) < t := ht
    rw [hfd t ht' y]
    have h1 := (hgb k hk S hkb t.toNNReal (Real.toNNReal_pos.2 ht')).2 y
    rw [Real.coe_toNNReal _ ht'.le] at h1
    refine h1.trans ?_
    have hy' : ‖y‖ ≤ ‖x₀‖ + 1 := by
      have := norm_le_norm_add_norm_sub' y x₀
      rw [Metric.mem_ball, dist_eq_norm] at hy
      linarith
    have hp : 0 ≤ t ^ (-(1 / 2 : ℝ)) * Real.exp (-(c₁ * t)) :=
      mul_nonneg (Real.rpow_nonneg ht'.le _) (Real.exp_pos _).le
    have hq : 1 + ‖y‖ ^ 2 ≤ 1 + (‖x₀‖ + 1) ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg y) hy' 2; linarith
    calc C₁ * S * (1 + ‖y‖ ^ 2) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-(c₁ * t))
        = (C₁ * S * (1 + ‖y‖ ^ 2)) * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-(c₁ * t))) := by ring
      _ ≤ bnd t := by
        show _ ≤ (C₁ * S * (1 + (‖x₀‖ + 1) ^ 2)) * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-(c₁ * t)))
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq (by positivity)) hp
  have hbint : Integrable bnd ν := hI₁.const_mul _
  -- integrability of `F x₀`
  have hFbound : ∀ z, ∀ᵐ t ∂ν, ‖F z t‖ ≤ C₂ * S * (1 + ‖z‖ ^ 2) * Real.exp (-(c₂ * t)) := by
    intro z
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : (0:ℝ) < t := ht
    have h1 := hee k hk S hkb z t.toNNReal
    rw [Real.coe_toNNReal _ ht'.le] at h1
    rw [Real.norm_eq_abs]; exact h1
  have hFint : Integrable (F x₀) ν :=
    (hI₂.const_mul (C₂ * S * (1 + ‖x₀‖ ^ 2))).mono' (hjm x₀).aestronglyMeasurable (by
      filter_upwards [hFbound x₀] with t ht; simpa [mul_assoc] using ht)
  have hD := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := ν) (F := F)
    (F' := fun y t => fderiv ℝ (fun z => F z t) y) (x₀ := x₀) (bound := bnd)
    (Metric.ball_mem_nhds x₀ one_pos)
    (Eventually.of_forall fun z => (hjm z).aestronglyMeasurable) hFint hF'm hbound hbint
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht y _
      exact (hdiff t ht y).hasFDerivAt)
  have hstein : steinSol P X μ k = fun z => -∫ t, F z t ∂ν := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hstein]; exact hD.neg
  · have hb0 : ∀ᵐ t ∂ν, ‖fderiv ℝ (fun z => F z t) x₀‖ ≤
        C₁ * S * (1 + ‖x₀‖ ^ 2) * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-(c₁ * t))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : (0:ℝ) < t := ht
      rw [hfd t ht' x₀]
      have h1 := (hgb k hk S hkb t.toNNReal (Real.toNNReal_pos.2 ht')).2 x₀
      rw [Real.coe_toNNReal _ ht'.le] at h1
      linarith
    calc _ ≤ ∫ t, C₁ * S * (1 + ‖x₀‖ ^ 2) * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-(c₁ * t))) ∂ν :=
          norm_integral_le_of_norm_le (hI₁.const_mul _) hb0
      _ = _ := integral_const_mul _ _
  · rw [hstein]
    simp only [abs_neg]
    rw [← Real.norm_eq_abs]
    calc _ ≤ ∫ t, C₂ * S * (1 + ‖x₀‖ ^ 2) * Real.exp (-(c₂ * t)) ∂ν :=
          norm_integral_le_of_norm_le (hI₂.const_mul _) (hFbound x₀)
      _ = _ := integral_const_mul _ _


/-- Proposition 3.1. -/
theorem prop31_proof (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d)
    (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X)
    (μ : Measure (E d)) [IsProbabilityMeasure μ] (hμ : IsInvariant P X μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : E d → ℝ, Measurable h → (∃ K : ℝ, ∀ y, |h y| ≤ K) →
      Differentiable ℝ (steinSol P X μ h) ∧
      ∀ x : E d,
        |steinSol P X μ h x| ≤ C * supNorm h * (1 + ‖x‖ ^ 2) ∧
        ‖gradient (steinSol P X μ h) x‖ ≤ C * supNorm h * (1 + ‖x‖ ^ 2) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, hgb⟩ := semigroup_gradient_bound M P B X hX μ hμ
  obtain ⟨C₂, c₂, hC₂, hc₂, hee⟩ := exp_ergodicity M P B X hX
  have hee' := fun h hh K hK x t => hee μ inferInstance hμ h hh K hK x t
  set I₁ := ∫ t in Ioi (0:ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-(c₁ * t)) with hI₁
  set I₂ := ∫ t in Ioi (0:ℝ), Real.exp (-(c₂ * t)) with hI₂
  have hI₁0 : 0 ≤ I₁ := setIntegral_nonneg measurableSet_Ioi (fun t ht =>
    mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le)
  have hI₂0 : 0 ≤ I₂ := setIntegral_nonneg measurableSet_Ioi (fun t _ => (Real.exp_pos _).le)
  refine ⟨C₂ * I₂ + C₁ * I₁ + 1, by positivity, fun h hh hb => ?_⟩
  obtain ⟨hS0, hSae⟩ := ess_bound h hb
  set S := supNorm h with hSdef
  have hkm := clamp_meas h hh S
  have hkb := clamp_bound h S hS0
  have he : clamp h S =ᵐ[volume] h := by
    filter_upwards [hSae] with y hy using clamp_eq h S y hy
  have hst : steinSol P X μ h = steinSol P X μ (clamp h S) :=
    stein_congr M P B X hX μ hμ h (clamp h S) hh hkm he.symm
  have key := fun x₀ => stein_bounded M P B X hX μ hμ C₁ c₁ hC₁ hc₁ hgb C₂ c₂ hC₂ hc₂ hee'
    (clamp h S) hkm S hS0 hkb x₀
  rw [hst]
  have hpos : ∀ x : E d, 0 ≤ S * (1 + ‖x‖ ^ 2) := fun x => by positivity
  refine ⟨fun x => (key x).1.differentiableAt, fun x => ⟨?_, ?_⟩⟩
  · refine (key x).2.2.trans ?_
    have := hpos x
    nlinarith [mul_nonneg (mul_nonneg hC₁.le hI₁0) this]
  · have hg : ‖gradient (steinSol P X μ (clamp h S)) x‖ =
        ‖fderiv ℝ (steinSol P X μ (clamp h S)) x‖ := by
      unfold gradient; exact LinearIsometryEquiv.norm_map _ _
    rw [hg, (key x).1.fderiv, norm_neg]
    refine (key x).2.1.trans ?_
    have := hpos x
    nlinarith [mul_nonneg (mul_nonneg hC₂.le hI₂0) this]

end GPhNGIDiffusion.OccupationCLT.P31

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem solution {d : ℕ} (M : GPhNGIDiffusion.OccupationCLT.Model d) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → GPhNGIDiffusion.OccupationCLT.E d)
    (X : GPhNGIDiffusion.OccupationCLT.E d → ℝ≥0 → Ω → GPhNGIDiffusion.OccupationCLT.E d)
    (hX : GPhNGIDiffusion.OccupationCLT.IsDiffusion M P B X)
    (μ : Measure (GPhNGIDiffusion.OccupationCLT.E d)) [IsProbabilityMeasure μ]
    (hμ : GPhNGIDiffusion.OccupationCLT.IsInvariant P X μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : GPhNGIDiffusion.OccupationCLT.E d → ℝ, Measurable h →
      (∃ K : ℝ, ∀ y, |h y| ≤ K) →
      Differentiable ℝ (GPhNGIDiffusion.OccupationCLT.steinSol P X μ h) ∧
      ∀ x : GPhNGIDiffusion.OccupationCLT.E d,
        |GPhNGIDiffusion.OccupationCLT.steinSol P X μ h x| ≤
          C * GPhNGIDiffusion.OccupationCLT.supNorm h * (1 + ‖x‖ ^ 2) ∧
        ‖gradient (GPhNGIDiffusion.OccupationCLT.steinSol P X μ h) x‖ ≤
          C * GPhNGIDiffusion.OccupationCLT.supNorm h * (1 + ‖x‖ ^ 2) :=
  GPhNGIDiffusion.OccupationCLT.P31.prop31_proof M P B X hX μ hμ
