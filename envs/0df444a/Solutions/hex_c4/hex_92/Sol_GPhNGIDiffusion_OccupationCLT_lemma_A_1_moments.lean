-- Prove2me | solution 1 for GPhNGIDiffusion.OccupationCLT.lemma_A_1_moments
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T09:13:20.490438+00:00
-- url     : https://prove2.me/submissions/2f0a05ab-6ad6-45e1-89df-e0eeb2058a8e

import Mathlib
import Definitions.hex_de.hex_7b.Def_GPhNGIDiffusion_OccupationCLT_Diffusion
import Theorems.hex_ef.hex_4f.Thm_GPhNGIDiffusion_OccupationCLT_drift_lipschitz
import Definitions.hex_a8.hex_6c.Def_GPhNGIDiffusion_OccupationCLT_Generator
import Theorems.hex_91.hex_17.Thm_GPhNGIDiffusion_OccupationCLT_dieker_gao_lyapunov
import Theorems.hex_8f.hex_f5.Thm_GPhNGIDiffusion_OccupationCLT_lyapunov_moment_bound
import Theorems.hex_48.hex_69.Thm_GPhNGIDiffusion_OccupationCLT_solution_adapted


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

namespace GPhNGIDiffusion.OccupationCLT.IM4

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ}

lemma sq_hasFDerivAt (V : E d → ℝ) (hV : ContDiff ℝ 2 V) (y : E d) :
    HasFDerivAt (fun z => V z * V z) ((2 * V y) • fderiv ℝ V y) y := by
  have hV' : HasFDerivAt V (fderiv ℝ V y) y := (hV.differentiable (by norm_num) y).hasFDerivAt
  refine (hV'.mul hV').congr_fderiv ?_
  rw [two_mul, add_smul]

lemma sq_fderiv (V : E d → ℝ) (hV : ContDiff ℝ 2 V) :
    fderiv ℝ (fun z => V z * V z) = fun y => (2 * V y) • fderiv ℝ V y :=
  funext fun y => (sq_hasFDerivAt V hV y).fderiv

lemma sq_fderiv2 (V : E d → ℝ) (hV : ContDiff ℝ 2 V) (y v w : E d) :
    fderiv ℝ (fderiv ℝ (fun z => V z * V z)) y v w =
      2 * fderiv ℝ V y v * fderiv ℝ V y w + 2 * V y * fderiv ℝ (fderiv ℝ V) y v w := by
  rw [sq_fderiv V hV]
  have hV' : HasFDerivAt V (fderiv ℝ V y) y := (hV.differentiable (by norm_num) y).hasFDerivAt
  have hD : HasFDerivAt (fderiv ℝ V) (fderiv ℝ (fderiv ℝ V) y) y :=
    ((hV.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) y).hasFDerivAt
  have h : HasFDerivAt (fun z => (2 * V z) • fderiv ℝ V z)
      ((2 * V y) • fderiv ℝ (fderiv ℝ V) y + ((2 : ℝ) • fderiv ℝ V y).smulRight (fderiv ℝ V y)) y :=
    (hV'.const_mul 2).smul hD
  rw [h.fderiv]
  simp only [ContinuousLinearMap.add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, ContinuousLinearMap.smulRight_apply]
  ring

lemma gen_sq_eq (M : Model d) (V : E d → ℝ) (hV : ContDiff ℝ 2 V) (y : E d) :
    M.gen (fun z => V z * V z) y = 2 * V y * M.gen V y + ∑ i, ∑ i', ∑ j,
        fderiv ℝ V y (EuclideanSpace.single i 1) * fderiv ℝ V y (EuclideanSpace.single i' 1) *
          M.σ i j * M.σ i' j := by
  unfold Model.gen
  simp only [sq_fderiv2 V hV]
  simp only [sq_fderiv V hV, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have e : ∀ i i' j, (2 * fderiv ℝ V y (EuclideanSpace.single i 1) *
        fderiv ℝ V y (EuclideanSpace.single i' 1) +
      2 * V y * fderiv ℝ (fderiv ℝ V) y (EuclideanSpace.single i 1) (EuclideanSpace.single i' 1)) *
        M.σ i j * M.σ i' j =
      2 * V y * (fderiv ℝ (fderiv ℝ V) y (EuclideanSpace.single i 1) (EuclideanSpace.single i' 1) *
        M.σ i j * M.σ i' j) +
      2 * (fderiv ℝ V y (EuclideanSpace.single i 1) *
        fderiv ℝ V y (EuclideanSpace.single i' 1) * M.σ i j * M.σ i' j) := by
    intro i i' j; ring
  simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

lemma gamma_le (σ : Matrix (Fin d) (Fin d) ℝ) (L : E d →L[ℝ] ℝ) :
    ∑ i, ∑ i', ∑ j, L (EuclideanSpace.single i 1) * L (EuclideanSpace.single i' 1) *
      σ i j * σ i' j ≤ (d * ‖L‖ ^ 2) * ∑ j, ∑ i, σ i j ^ 2 := by
  set a : Fin d → ℝ := fun i => L (EuclideanSpace.single i 1) with ha
  have h : ∑ i, ∑ i', ∑ j, a i * a i' * σ i j * σ i' j = ∑ j, (∑ i, a i * σ i j) ^ 2 := by
    calc ∑ i, ∑ i', ∑ j, a i * a i' * σ i j * σ i' j
        = ∑ i, ∑ j, ∑ i', a i * a i' * σ i j * σ i' j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ j, ∑ i, ∑ i', a i * a i' * σ i j * σ i' j := Finset.sum_comm
      _ = ∑ j, (∑ i, a i * σ i j) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
          ring
  have ha2 : ∑ i, a i ^ 2 ≤ d * ‖L‖ ^ 2 := by
    have : ∀ i, a i ^ 2 ≤ ‖L‖ ^ 2 := by
      intro i
      have h1 := L.le_opNorm (EuclideanSpace.single i 1)
      rw [PiLp.norm_single, norm_one, mul_one] at h1
      have h2 : |a i| ≤ ‖L‖ := by rw [← Real.norm_eq_abs]; exact h1
      nlinarith [abs_nonneg (a i), sq_abs (a i)]
    calc ∑ i, a i ^ 2 ≤ ∑ _i : Fin d, ‖L‖ ^ 2 := Finset.sum_le_sum fun i _ => this i
      _ = d * ‖L‖ ^ 2 := by simp
  show ∑ i, ∑ i', ∑ j, a i * a i' * σ i j * σ i' j ≤ _
  rw [h, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  exact mul_le_mul_of_nonneg_right ha2 (Finset.sum_nonneg fun i _ => sq_nonneg _)

/-- Lyapunov condition for `V²` (Lemma A.2 with `ℓ = 2`). -/
lemma gen_sq_le (M : Model d) (V : E d → ℝ) (hV : ContDiff ℝ 2 V) (a C c₁ k : ℝ) (ha : 0 < a)
    (hc₁ : 0 < c₁) (hk : 0 ≤ k) (hlow : ∀ y, a * ‖y‖ ^ 2 ≤ V y)
    (hgrad : ∀ y, ‖fderiv ℝ V y‖ ≤ C * (1 + ‖y‖)) (hgen : ∀ y, M.gen V y ≤ -c₁ * V y + k) :
    ∃ k₂ : ℝ, 0 ≤ k₂ ∧ ∀ y, M.gen (fun z => V z * V z) y ≤ -c₁ * (V y * V y) + k₂ := by
  set Sσ := ∑ j, ∑ i, M.σ i j ^ 2 with hSσ
  have hSσ0 : 0 ≤ Sσ := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg _
  set K₀ := d * (2 * C ^ 2) * Sσ with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  set β := 2 * k + K₀ / a with hβ
  refine ⟨K₀ + β ^ 2 / (4 * c₁), by positivity, fun y => ?_⟩
  rw [gen_sq_eq M V hV y]
  have hV0 : 0 ≤ V y := le_trans (by positivity) (hlow y)
  have hΓ := gamma_le M.σ (fderiv ℝ V y)
  have hL : ‖fderiv ℝ V y‖ ^ 2 ≤ 2 * C ^ 2 * (1 + V y / a) := by
    have h1 : ‖fderiv ℝ V y‖ ^ 2 ≤ (C * (1 + ‖y‖)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hgrad y) 2
    have h2 : (C * (1 + ‖y‖)) ^ 2 ≤ 2 * C ^ 2 * (1 + ‖y‖ ^ 2) := by
      nlinarith [sq_nonneg (‖y‖ - 1), sq_nonneg C, mul_nonneg (sq_nonneg C) (sq_nonneg (‖y‖ - 1))]
    have h3 : ‖y‖ ^ 2 ≤ V y / a := by rw [le_div_iff₀ ha]; linarith [hlow y]
    have h4 : 2 * C ^ 2 * (1 + ‖y‖ ^ 2) ≤ 2 * C ^ 2 * (1 + V y / a) := by
      have : 0 ≤ 2 * C ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_left (by linarith) this
    linarith
  have hΓ2 : (d * ‖fderiv ℝ V y‖ ^ 2) * Sσ ≤ K₀ * (1 + V y / a) := by
    have : (d * ‖fderiv ℝ V y‖ ^ 2) ≤ d * (2 * C ^ 2 * (1 + V y / a)) :=
      mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg d)
    calc (d * ‖fderiv ℝ V y‖ ^ 2) * Sσ ≤ (d * (2 * C ^ 2 * (1 + V y / a))) * Sσ :=
          mul_le_mul_of_nonneg_right this hSσ0
      _ = K₀ * (1 + V y / a) := by rw [hK₀]; ring
  have hG1 : 2 * V y * M.gen V y ≤ 2 * V y * (-c₁ * V y + k) :=
    mul_le_mul_of_nonneg_left (hgen y) (by positivity)
  have hsq : 0 ≤ c₁ * (V y - β / (2 * c₁)) ^ 2 := mul_nonneg hc₁.le (sq_nonneg _)
  have hexp : c₁ * (V y - β / (2 * c₁)) ^ 2 = c₁ * V y ^ 2 - β * V y + β ^ 2 / (4 * c₁) := by
    field_simp; ring
  have hdiv : K₀ * (1 + V y / a) = K₀ + K₀ / a * V y := by field_simp
  rw [hexp] at hsq
  rw [hdiv] at hΓ2
  have hβe : β * V y = 2 * k * V y + K₀ / a * V y := by rw [hβ]; ring
  nlinarith [hΓ, hΓ2, hG1, hsq, hβe]

end GPhNGIDiffusion.OccupationCLT.IM4


open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.IM4

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- `∫ W dμ ≤ k/c` for an invariant `μ` and a Lyapunov function `W`. -/
lemma invariant_lyap_bound (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d)
    (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X) (μ : Measure (E d))
    [IsProbabilityMeasure μ] (hμ : IsInvariant P X μ)
    (W : E d → ℝ) (hW : ContDiff ℝ 2 W) (hW0 : ∀ y, 0 ≤ W y)
    (hcoer : ∀ R : ℝ, ∃ r : ℝ, ∀ y, W y ≤ R → ‖y‖ ≤ r)
    (m : ℕ) (hm : 1 ≤ m) (Cw : ℝ) (hpoly : ∀ y, W y ≤ Cw * (1 + ‖y‖ ^ m))
    (c k : ℝ) (hc : 0 < c) (hk : 0 ≤ k) (hgen : ∀ y, M.gen W y ≤ -c * W y + k) :
    ∫⁻ y, ENNReal.ofReal (W y) ∂μ ≤ ENNReal.ofReal (k / c) := by
  have hP : IsProbabilityMeasure P := hX.1
  have hsol := hX.2.2
  have hXm : ∀ x s, Measurable (X x s) := fun x =>
    (solution_adapted M.g M.Cop.toNNReal (drift_lipschitz M).1 M.σ B hX.2.1.1 X hsol x).2.1
  have hWc : Continuous W := hW.continuous
  -- truncated bound
  have htr : ∀ K : ℕ, ∫⁻ y, ENNReal.ofReal (min (W y) K) ∂μ ≤ ENNReal.ofReal (k / c) := by
    intro K
    set F : ℕ → E d → ℝ≥0∞ := fun n y =>
      ENNReal.ofReal (min (Real.exp (-c * n) * W y + k / c) K) with hF
    have hstep : ∀ n : ℕ, ∫⁻ y, ENNReal.ofReal (min (W y) K) ∂μ ≤ ∫⁻ y, F n y ∂μ := by
      intro n
      have hh : Measurable fun y => ENNReal.ofReal (min (W y) K) :=
        ENNReal.measurable_ofReal.comp (hWc.measurable.min measurable_const)
      rw [← invariant_lintegral P X (n : ℝ≥0) (joint_meas M B X hsol hXm _) μ hμ _ hh]
      refine lintegral_mono fun y => ?_
      obtain ⟨hint, hle⟩ := lyapunov_moment_bound M P B X hX W hW hW0 hcoer m hm Cw hpoly c k hc
        hk hgen y (n : ℝ≥0)
      have e1 : ∫⁻ ω, ENNReal.ofReal (min (W (X y (n : ℝ≥0) ω)) K) ∂P ≤
          ENNReal.ofReal (∫ ω, W (X y (n : ℝ≥0) ω) ∂P) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω => hW0 _)]
        exact lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (min_le_left _ _)
      have e2 : ∫⁻ ω, ENNReal.ofReal (min (W (X y (n : ℝ≥0) ω)) K) ∂P ≤ ENNReal.ofReal K := by
        calc ∫⁻ ω, ENNReal.ofReal (min (W (X y (n : ℝ≥0) ω)) K) ∂P
            ≤ ∫⁻ _ω, ENNReal.ofReal K ∂P :=
              lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (min_le_right _ _)
          _ = ENNReal.ofReal K := by simp
      have hb : ∫ ω, W (X y (n : ℝ≥0) ω) ∂P ≤ Real.exp (-c * n) * W y + k / c := by
        have : k / c * (1 - Real.exp (-c * ((n : ℝ≥0) : ℝ))) ≤ k / c :=
          mul_le_of_le_one_right (by positivity) (by linarith [Real.exp_pos (-c * ((n : ℝ≥0) : ℝ))])
        simp only [NNReal.coe_natCast] at hle this
        linarith
      simp only [hF]
      rw [ENNReal.ofReal_mono.map_min]
      exact le_min (e1.trans (ENNReal.ofReal_le_ofReal hb)) e2
    have hlim : Tendsto (fun n => ∫⁻ y, F n y ∂μ) atTop
        (𝓝 (∫⁻ _y, ENNReal.ofReal (min (k / c) K) ∂μ)) := by
      refine tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal K)
        (fun n => ?_) (fun n => Eventually.of_forall fun y => ?_) (by simp)
        (Eventually.of_forall fun y => ?_)
      · exact ENNReal.measurable_ofReal.comp
          (((measurable_const.mul hWc.measurable).add measurable_const).min measurable_const)
      · exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
      · have hexp : Tendsto (fun n : ℕ => Real.exp (-c * n)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ => c * (n : ℝ)) atTop atTop :=
            Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop
          have := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
          refine this.congr fun n => ?_
          simp [neg_mul]
        have h2 : Tendsto (fun n : ℕ => min (Real.exp (-c * n) * W y + k / c) K) atTop
            (𝓝 (min (k / c) K)) := by
          have := ((hexp.mul_const (W y)).add_const (k / c)).min
            (tendsto_const_nhds (x := (K : ℝ)))
          simpa using this
        exact (ENNReal.continuous_ofReal.tendsto _).comp h2
    have hfin := ge_of_tendsto' hlim hstep
    refine hfin.trans ?_
    simp only [lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
  -- monotone convergence in `K`
  have hsup : ∀ y, ENNReal.ofReal (W y) = ⨆ K : ℕ, ENNReal.ofReal (min (W y) K) := by
    intro y
    refine le_antisymm ?_ (iSup_le fun K => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨K, hK⟩ := exists_nat_ge (W y)
    refine le_trans ?_ (le_iSup _ K)
    rw [min_eq_left hK]
  simp_rw [hsup]
  rw [lintegral_iSup]
  · exact iSup_le htr
  · exact fun K => ENNReal.measurable_ofReal.comp (hWc.measurable.min measurable_const)
  · intro K K' hKK' y
    exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hKK'))

theorem invariant_moment_four (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d)
    (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X) (μ : Measure (E d))
    [IsProbabilityMeasure μ] (hμ : IsInvariant P X μ) :
    ∫⁻ y, ‖y‖ₑ ^ 4 ∂μ < ∞ := by
  obtain ⟨V, hV, a, A, Bc, C, c₁, k, ha, hc₁, hk, hbd, hgrad, hgen⟩ := dieker_gao_lyapunov M
  have hV0 : ∀ y, 0 ≤ V y := fun y => le_trans (by positivity) (hbd y).1
  obtain ⟨k₂, hk₂, hgen2⟩ := gen_sq_le M V hV a C c₁ k ha hc₁ hk (fun y => (hbd y).1) hgrad hgen
  set W : E d → ℝ := fun z => V z * V z with hWdef
  have hW : ContDiff ℝ 2 W := hV.mul hV
  have hW0 : ∀ y, 0 ≤ W y := fun y => mul_self_nonneg _
  have hcoer : ∀ R : ℝ, ∃ r : ℝ, ∀ y, W y ≤ R → ‖y‖ ≤ r := by
    intro R
    refine ⟨Real.sqrt (Real.sqrt |R| / a), fun y hy => ?_⟩
    have h1 : V y ≤ Real.sqrt |R| := by
      rw [← Real.sqrt_sq (hV0 y)]
      exact Real.sqrt_le_sqrt (by nlinarith [le_abs_self R])
    have h2 : ‖y‖ ^ 2 ≤ Real.sqrt |R| / a := by
      rw [le_div_iff₀ ha]; nlinarith [(hbd y).1]
    have := Real.abs_le_sqrt h2
    rwa [abs_of_nonneg (norm_nonneg _)] at this
  have hpoly : ∀ y, W y ≤ (2 * (A ^ 2 + Bc ^ 2)) * (1 + ‖y‖ ^ 4) := by
    intro y
    have h1 : V y ≤ |A| * ‖y‖ ^ 2 + |Bc| := by
      have := (hbd y).2
      have h2 : A * ‖y‖ ^ 2 ≤ |A| * ‖y‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)
      linarith [le_abs_self Bc]
    have h3 : W y ≤ (|A| * ‖y‖ ^ 2 + |Bc|) ^ 2 := by
      simp only [hWdef]; rw [sq]; exact mul_self_le_mul_self (hV0 y) h1
    have h4 : (|A| * ‖y‖ ^ 2 + |Bc|) ^ 2 ≤ 2 * (A ^ 2 + Bc ^ 2) * (1 + ‖y‖ ^ 4) := by
      have e1 : (|A| * ‖y‖ ^ 2) ^ 2 = A ^ 2 * ‖y‖ ^ 4 := by rw [mul_pow, sq_abs]; ring
      have e2 : |Bc| ^ 2 = Bc ^ 2 := sq_abs Bc
      nlinarith [sq_nonneg (|A| * ‖y‖ ^ 2 - |Bc|), sq_nonneg A, sq_nonneg Bc,
        pow_nonneg (norm_nonneg y) 4]
    linarith
  have hbound := invariant_lyap_bound M P B X hX μ hμ W hW hW0 hcoer 4 (by norm_num) _ hpoly
    c₁ k₂ hc₁ hk₂ hgen2
  have hpt : ∀ y, ‖y‖ₑ ^ 4 ≤ ENNReal.ofReal (1 / a ^ 2) * ENNReal.ofReal (W y) := by
    intro y
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := (hbd y).1
    have h2 : (a * ‖y‖ ^ 2) ^ 2 ≤ W y := by
      simp only [hWdef]; rw [sq]; exact mul_self_le_mul_self (by positivity) h1
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    nlinarith
  calc ∫⁻ y, ‖y‖ₑ ^ 4 ∂μ ≤ ∫⁻ y, ENNReal.ofReal (1 / a ^ 2) * ENNReal.ofReal (W y) ∂μ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (1 / a ^ 2) * ∫⁻ y, ENNReal.ofReal (W y) ∂μ :=
        lintegral_const_mul _ (ENNReal.measurable_ofReal.comp hW.continuous.measurable)
    _ ≤ ENNReal.ofReal (1 / a ^ 2) * ENNReal.ofReal (k₂ / c₁) := by gcongr
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

end GPhNGIDiffusion.OccupationCLT.IM4


open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.LA1

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ}

lemma pow_hasFDerivAt (V : E d → ℝ) (hV : ContDiff ℝ 2 V) (n : ℕ) (y : E d) :
    HasFDerivAt (fun z => V z ^ n) ((n * V y ^ (n - 1)) • fderiv ℝ V y) y := by
  have hV' : HasFDerivAt V (fderiv ℝ V y) y := (hV.differentiable (by norm_num) y).hasFDerivAt
  have := hV'.pow n
  simpa [nsmul_eq_mul] using this

lemma pow_fderiv (V : E d → ℝ) (hV : ContDiff ℝ 2 V) (n : ℕ) :
    fderiv ℝ (fun z => V z ^ n) = fun y => (n * V y ^ (n - 1)) • fderiv ℝ V y :=
  funext fun y => (pow_hasFDerivAt V hV n y).fderiv

lemma pow_fderiv2 (V : E d → ℝ) (hV : ContDiff ℝ 2 V) (n : ℕ) (y v w : E d) :
    fderiv ℝ (fderiv ℝ (fun z => V z ^ n)) y v w =
      n * (((n - 1 : ℕ) : ℝ) * V y ^ (n - 1 - 1)) * fderiv ℝ V y v * fderiv ℝ V y w +
        n * V y ^ (n - 1) * fderiv ℝ (fderiv ℝ V) y v w := by
  rw [pow_fderiv V hV n]
  have hV' : HasFDerivAt V (fderiv ℝ V y) y := (hV.differentiable (by norm_num) y).hasFDerivAt
  have hD : HasFDerivAt (fderiv ℝ V) (fderiv ℝ (fderiv ℝ V) y) y :=
    ((hV.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) y).hasFDerivAt
  have hp : HasFDerivAt (fun z => V z ^ (n - 1))
      ((((n - 1 : ℕ) : ℝ) * V y ^ (n - 1 - 1)) • fderiv ℝ V y) y := by
    have := hV'.pow (n - 1)
    simpa [nsmul_eq_mul] using this
  have h : HasFDerivAt (fun z => (n * V z ^ (n - 1)) • fderiv ℝ V z)
      ((n * V y ^ (n - 1)) • fderiv ℝ (fderiv ℝ V) y +
        ((n : ℝ) • ((((n - 1 : ℕ) : ℝ) * V y ^ (n - 1 - 1)) • fderiv ℝ V y)).smulRight
          (fderiv ℝ V y)) y :=
    (hp.const_mul (n : ℝ)).smul hD
  rw [h.fderiv]
  simp only [ContinuousLinearMap.add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, ContinuousLinearMap.smulRight_apply]
  ring

/-- `Γ(V) = Σ_j (Σ_i ∂_iV σ_ij)²` written as a triple sum. -/
noncomputable def Gam (M : Model d) (V : E d → ℝ) (y : E d) : ℝ :=
  ∑ i, ∑ i', ∑ j, fderiv ℝ V y (EuclideanSpace.single i 1) *
    fderiv ℝ V y (EuclideanSpace.single i' 1) * M.σ i j * M.σ i' j

lemma gen_pow_eq (M : Model d) (V : E d → ℝ) (hV : ContDiff ℝ 2 V) (n : ℕ) (y : E d) :
    M.gen (fun z => V z ^ n) y = n * V y ^ (n - 1) * M.gen V y +
      (n * ((n - 1 : ℕ) : ℝ) / 2) * V y ^ (n - 1 - 1) * Gam M V y := by
  unfold Model.gen Gam
  simp only [pow_fderiv2 V hV n]
  simp only [pow_fderiv V hV n, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  set a := (n : ℝ) * (((n - 1 : ℕ) : ℝ) * V y ^ (n - 1 - 1))
  set b := (n : ℝ) * V y ^ (n - 1)
  have e : ∀ i i' j, (a * fderiv ℝ V y (EuclideanSpace.single i 1) *
        fderiv ℝ V y (EuclideanSpace.single i' 1) +
      b * fderiv ℝ (fderiv ℝ V) y (EuclideanSpace.single i 1) (EuclideanSpace.single i' 1)) *
        M.σ i j * M.σ i' j =
      b * (fderiv ℝ (fderiv ℝ V) y (EuclideanSpace.single i 1) (EuclideanSpace.single i' 1) *
        M.σ i j * M.σ i' j) +
      a * (fderiv ℝ V y (EuclideanSpace.single i 1) *
        fderiv ℝ V y (EuclideanSpace.single i' 1) * M.σ i j * M.σ i' j) := by
    intro i i' j; ring
  simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [a, b]
  ring

/-- `-c v^{m+2} + α v^{m+1} + β v^m` is bounded above on `v ≥ 0`. -/
lemma poly_bound (c α β : ℝ) (hc : 0 < c) (hα : 0 ≤ α) (hβ : 0 ≤ β) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℝ, 0 ≤ v → -c * v ^ (m + 2) + α * v ^ (m + 1) + β * v ^ m ≤ C := by
  set R := max 1 ((α + β) / c) with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  refine ⟨α * R ^ (m + 1) + β * R ^ m, by positivity, fun v hv => ?_⟩
  rcases le_or_gt v R with hvR | hvR
  · have h1 : v ^ (m + 1) ≤ R ^ (m + 1) := pow_le_pow_left₀ hv hvR _
    have h2 : v ^ m ≤ R ^ m := pow_le_pow_left₀ hv hvR _
    have h3 : 0 ≤ c * v ^ (m + 2) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hα, mul_le_mul_of_nonneg_left h2 hβ]
  · have hv1 : 1 ≤ v := le_trans hR1 hvR.le
    have hvc : (α + β) / c ≤ v := le_trans (le_max_right _ _) hvR.le
    have hvc' : α + β ≤ c * v := by rw [div_le_iff₀ hc] at hvc; linarith
    have hm : v ^ m ≤ v ^ (m + 1) := pow_le_pow_right₀ hv1 (Nat.le_succ m)
    have hpm : 0 ≤ v ^ (m + 1) := by positivity
    have e : -c * v ^ (m + 2) + α * v ^ (m + 1) + β * v ^ (m + 1) =
        v ^ (m + 1) * (α + β - c * v) := by ring
    have : v ^ (m + 1) * (α + β - c * v) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hpm (by linarith)
    have hb : β * v ^ m ≤ β * v ^ (m + 1) := mul_le_mul_of_nonneg_left hm hβ
    have hC : 0 ≤ α * R ^ (m + 1) + β * R ^ m := by positivity
    linarith

/-- Lyapunov condition for `V^ℓ` (Lemma A.1, first display). -/
lemma gen_pow_le (M : Model d) (V : E d → ℝ) (hV : ContDiff ℝ 2 V) (a C c₁ k : ℝ) (ha : 0 < a)
    (hc₁ : 0 < c₁) (hk : 0 ≤ k) (hlow : ∀ y, a * ‖y‖ ^ 2 ≤ V y)
    (hgrad : ∀ y, ‖fderiv ℝ V y‖ ≤ C * (1 + ‖y‖)) (hgen : ∀ y, M.gen V y ≤ -c₁ * V y + k)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ kn : ℝ, 0 ≤ kn ∧ ∀ y, M.gen (fun z => V z ^ n) y ≤ -c₁ * V y ^ n + kn := by
  set Sσ := ∑ j, ∑ i, M.σ i j ^ 2 with hSσ
  have hSσ0 : 0 ≤ Sσ := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg _
  set K₀ := d * (2 * C ^ 2) * Sσ with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  -- bound on Γ
  have hΓ : ∀ y, Gam M V y ≤ K₀ + K₀ / a * V y := by
    intro y
    have hΓ := IM4.gamma_le M.σ (fderiv ℝ V y)
    have hL : ‖fderiv ℝ V y‖ ^ 2 ≤ 2 * C ^ 2 * (1 + V y / a) := by
      have h1 : ‖fderiv ℝ V y‖ ^ 2 ≤ (C * (1 + ‖y‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hgrad y) 2
      have h2 : (C * (1 + ‖y‖)) ^ 2 ≤ 2 * C ^ 2 * (1 + ‖y‖ ^ 2) := by
        nlinarith [sq_nonneg (‖y‖ - 1), sq_nonneg C, mul_nonneg (sq_nonneg C) (sq_nonneg (‖y‖ - 1))]
      have h3 : ‖y‖ ^ 2 ≤ V y / a := by rw [le_div_iff₀ ha]; linarith [hlow y]
      have h4 : 2 * C ^ 2 * (1 + ‖y‖ ^ 2) ≤ 2 * C ^ 2 * (1 + V y / a) := by
        have : 0 ≤ 2 * C ^ 2 := by positivity
        exact mul_le_mul_of_nonneg_left (by linarith) this
      linarith
    have : (d * ‖fderiv ℝ V y‖ ^ 2) * Sσ ≤ K₀ * (1 + V y / a) := by
      have : (d * ‖fderiv ℝ V y‖ ^ 2) ≤ d * (2 * C ^ 2 * (1 + V y / a)) :=
        mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg d)
      calc (d * ‖fderiv ℝ V y‖ ^ 2) * Sσ ≤ (d * (2 * C ^ 2 * (1 + V y / a))) * Sσ :=
            mul_le_mul_of_nonneg_right this hSσ0
        _ = K₀ * (1 + V y / a) := by rw [hK₀]; ring
    have e : K₀ * (1 + V y / a) = K₀ + K₀ / a * V y := by field_simp
    unfold Gam; linarith
  have hV0 : ∀ y, 0 ≤ V y := fun y => le_trans (by positivity) (hlow y)
  obtain ⟨m, rfl⟩ | h1 : (∃ m, n = m + 2) ∨ n = 1 := by
    rcases n with _ | _ | m
    · omega
    · right; rfl
    · left; exact ⟨m, rfl⟩
  · -- n = m + 2
    set γ : ℝ := ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / 2 * K₀ with hγ
    have hγ0 : 0 ≤ γ := by positivity
    obtain ⟨Cb, hCb0, hCb⟩ := poly_bound (c₁ * (m + 1)) ((m + 2 : ℕ) * k + γ / a) γ
      (by positivity) (by positivity) hγ0 m
    refine ⟨Cb, hCb0, fun y => ?_⟩
    rw [gen_pow_eq M V hV (m + 2) y]
    have e1 : m + 2 - 1 = m + 1 := by omega
    have e2 : m + 1 - 1 = m := by omega
    rw [e1, e2]
    set v := V y
    have hv := hV0 y
    have hG1 : ((m + 2 : ℕ) : ℝ) * v ^ (m + 1) * M.gen V y ≤
        ((m + 2 : ℕ) : ℝ) * v ^ (m + 1) * (-c₁ * v + k) :=
      mul_le_mul_of_nonneg_left (hgen y) (by positivity)
    have hG2 : (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / 2) * v ^ m * Gam M V y ≤
        (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / 2) * v ^ m * (K₀ + K₀ / a * v) :=
      mul_le_mul_of_nonneg_left (hΓ y) (by positivity)
    have hB := hCb v hv
    have e3 : (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / 2) * v ^ m * (K₀ + K₀ / a * v) =
        γ * v ^ m + γ / a * v ^ (m + 1) := by
      rw [hγ]; ring
    have e4 : ((m + 2 : ℕ) : ℝ) * v ^ (m + 1) * (-c₁ * v + k) =
        -c₁ * v ^ (m + 2) - c₁ * (m + 1) * v ^ (m + 2) + ((m + 2 : ℕ) : ℝ) * k * v ^ (m + 1) := by
      push_cast; ring
    have e5 : -(c₁ * (m + 1)) * v ^ (m + 2) + (((m + 2 : ℕ) : ℝ) * k + γ / a) * v ^ (m + 1) +
        γ * v ^ m = -c₁ * (m + 1) * v ^ (m + 2) + ((m + 2 : ℕ) : ℝ) * k * v ^ (m + 1) +
          (γ * v ^ m + γ / a * v ^ (m + 1)) := by ring
    linarith
  · subst h1
    refine ⟨k, hk, fun y => ?_⟩
    rw [gen_pow_eq M V hV 1 y]
    simp only [Nat.sub_self, pow_zero, Nat.cast_one, Nat.cast_zero, mul_zero, zero_div,
      zero_mul, add_zero, one_mul, pow_one]
    exact hgen y

end GPhNGIDiffusion.OccupationCLT.LA1


open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.LA1

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

lemma one_add_pow_le (s : ℝ) (hs : 0 ≤ s) (n : ℕ) : (1 + s) ^ n ≤ 2 ^ n * (1 + s ^ n) := by
  have h1 : 1 + s ≤ 2 * max 1 s := by
    rcases le_total 1 s with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have h2 : (1 + s) ^ n ≤ (2 * max 1 s) ^ n := pow_le_pow_left₀ (by positivity) h1 n
  have h3 : (max 1 s) ^ n ≤ 1 + s ^ n := by
    rcases le_total 1 s with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h, one_pow]; linarith [pow_nonneg hs n]
  rw [mul_pow] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))

theorem lemma_A_1_moments_proof (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d)
    (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X) :
    ∃ V : E d → ℝ, ContDiff ℝ 2 V ∧ ∃ a A Bc C c₁ : ℝ, 0 < a ∧ 0 < c₁ ∧
      (∀ y, a * ‖y‖ ^ 2 ≤ V y ∧ V y ≤ A * ‖y‖ ^ 2 + Bc) ∧
      (∀ y, ‖fderiv ℝ V y‖ ≤ C * (1 + ‖y‖)) ∧
      ∀ ℓ : ℕ, 1 ≤ ℓ → ∃ cℓ : ℝ, 0 ≤ cℓ ∧
        (∀ y, M.gen (fun z => V z ^ ℓ) y ≤ -c₁ * V y ^ ℓ + cℓ) ∧
        (∀ (x : E d) (t : ℝ≥0), Integrable (fun ω => V (X x t ω) ^ ℓ) P ∧
          ∫ ω, V (X x t ω) ^ ℓ ∂P ≤
            Real.exp (-c₁ * t) * V x ^ ℓ + cℓ / c₁ * (1 - Real.exp (-c₁ * t))) ∧
        ∀ μ : Measure (E d), IsProbabilityMeasure μ → IsInvariant P X μ →
          ∫⁻ y, ENNReal.ofReal (V y ^ ℓ) ∂μ ≤ ENNReal.ofReal (cℓ / c₁) ∧
          ∫⁻ y, ‖y‖ₑ ^ (2 * ℓ) ∂μ ≤ ENNReal.ofReal (cℓ / (c₁ * a ^ ℓ)) := by
  obtain ⟨V, hV, a, A, Bc, C, c₁, k, ha, hc₁, hk, hbd, hgrad, hgen⟩ := dieker_gao_lyapunov M
  refine ⟨V, hV, a, A, Bc, C, c₁, ha, hc₁, hbd, hgrad, fun ℓ hℓ => ?_⟩
  have hV0 : ∀ y, 0 ≤ V y := fun y => le_trans (by positivity) (hbd y).1
  obtain ⟨kℓ, hkℓ, hgenℓ⟩ := gen_pow_le M V hV a C c₁ k ha hc₁ hk (fun y => (hbd y).1) hgrad
    hgen ℓ hℓ
  set W : E d → ℝ := fun z => V z ^ ℓ with hWdef
  have hW : ContDiff ℝ 2 W := hV.pow ℓ
  have hW0 : ∀ y, 0 ≤ W y := fun y => pow_nonneg (hV0 y) ℓ
  have hcoer : ∀ R : ℝ, ∃ r : ℝ, ∀ y, W y ≤ R → ‖y‖ ≤ r := by
    intro R
    refine ⟨Real.sqrt (max R 1 / a), fun y hy => ?_⟩
    have h1 : V y ≤ max R 1 := by
      rcases le_total (V y) 1 with h | h
      · exact h.trans (le_max_right _ _)
      · have : V y ≤ V y ^ ℓ := by
          calc V y = V y ^ 1 := (pow_one _).symm
            _ ≤ V y ^ ℓ := pow_le_pow_right₀ h hℓ
        exact (this.trans hy).trans (le_max_left _ _)
    have h2 : ‖y‖ ^ 2 ≤ max R 1 / a := by
      rw [le_div_iff₀ ha]; nlinarith [(hbd y).1]
    have := Real.abs_le_sqrt h2
    rwa [abs_of_nonneg (norm_nonneg _)] at this
  set Cw : ℝ := (|A| + |Bc|) ^ ℓ * 2 ^ ℓ with hCw
  have hpoly : ∀ y, W y ≤ Cw * (1 + ‖y‖ ^ (2 * ℓ)) := by
    intro y
    have h1 : V y ≤ (|A| + |Bc|) * (1 + ‖y‖ ^ 2) := by
      have := (hbd y).2
      have h2 : A * ‖y‖ ^ 2 ≤ |A| * ‖y‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)
      have h3 : 0 ≤ |A| * ‖y‖ ^ 2 := by positivity
      nlinarith [le_abs_self Bc, abs_nonneg A, abs_nonneg Bc, sq_nonneg ‖y‖]
    have h3 : W y ≤ ((|A| + |Bc|) * (1 + ‖y‖ ^ 2)) ^ ℓ := pow_le_pow_left₀ (hV0 y) h1 ℓ
    have h4 := one_add_pow_le (‖y‖ ^ 2) (by positivity) ℓ
    rw [mul_pow] at h3
    rw [← pow_mul] at h4
    calc W y ≤ (|A| + |Bc|) ^ ℓ * (1 + ‖y‖ ^ 2) ^ ℓ := h3
      _ ≤ (|A| + |Bc|) ^ ℓ * (2 ^ ℓ * (1 + ‖y‖ ^ (2 * ℓ))) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = Cw * (1 + ‖y‖ ^ (2 * ℓ)) := by rw [hCw]; ring
  have h2ℓ : 1 ≤ 2 * ℓ := by omega
  refine ⟨kℓ, hkℓ, hgenℓ, fun x t => ?_, fun μ hμp hμ => ?_⟩
  · exact lyapunov_moment_bound M P B X hX W hW hW0 hcoer (2 * ℓ) h2ℓ Cw hpoly c₁ kℓ hc₁ hkℓ
      hgenℓ x t
  · have hbound := IM4.invariant_lyap_bound M P B X hX μ hμ W hW hW0 hcoer (2 * ℓ) h2ℓ Cw hpoly
      c₁ kℓ hc₁ hkℓ hgenℓ
    refine ⟨hbound, ?_⟩
    have hpt : ∀ y, ‖y‖ₑ ^ (2 * ℓ) ≤ ENNReal.ofReal (1 / a ^ ℓ) * ENNReal.ofReal (W y) := by
      intro y
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ‖y‖ ^ 2 ≤ V y / a := by rw [le_div_iff₀ ha]; linarith [(hbd y).1]
      have h2 : (‖y‖ ^ 2) ^ ℓ ≤ (V y / a) ^ ℓ := pow_le_pow_left₀ (by positivity) h1 ℓ
      rw [← pow_mul, div_pow] at h2
      calc ‖y‖ ^ (2 * ℓ) ≤ V y ^ ℓ / a ^ ℓ := h2
        _ = 1 / a ^ ℓ * W y := by rw [hWdef]; ring
    calc ∫⁻ y, ‖y‖ₑ ^ (2 * ℓ) ∂μ
        ≤ ∫⁻ y, ENNReal.ofReal (1 / a ^ ℓ) * ENNReal.ofReal (W y) ∂μ := lintegral_mono hpt
      _ = ENNReal.ofReal (1 / a ^ ℓ) * ∫⁻ y, ENNReal.ofReal (W y) ∂μ := by
          rw [lintegral_const_mul]
          exact ENNReal.measurable_ofReal.comp hW.continuous.measurable
      _ ≤ ENNReal.ofReal (1 / a ^ ℓ) * ENNReal.ofReal (kℓ / c₁) := by gcongr
      _ = ENNReal.ofReal (kℓ / (c₁ * a ^ ℓ)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp

end GPhNGIDiffusion.OccupationCLT.LA1


open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem solution {d : ℕ} (M : GPhNGIDiffusion.OccupationCLT.Model d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℝ≥0 → Ω → GPhNGIDiffusion.OccupationCLT.E d)
    (X : GPhNGIDiffusion.OccupationCLT.E d → ℝ≥0 → Ω → GPhNGIDiffusion.OccupationCLT.E d)
    (hX : GPhNGIDiffusion.OccupationCLT.IsDiffusion M P B X) :
    ∃ V : GPhNGIDiffusion.OccupationCLT.E d → ℝ, ContDiff ℝ 2 V ∧ ∃ a A Bc C c₁ : ℝ, 0 < a ∧ 0 < c₁ ∧
      (∀ y, a * ‖y‖ ^ 2 ≤ V y ∧ V y ≤ A * ‖y‖ ^ 2 + Bc) ∧
      (∀ y, ‖fderiv ℝ V y‖ ≤ C * (1 + ‖y‖)) ∧
      ∀ ℓ : ℕ, 1 ≤ ℓ → ∃ cℓ : ℝ, 0 ≤ cℓ ∧
        (∀ y, M.gen (fun z => V z ^ ℓ) y ≤ -c₁ * V y ^ ℓ + cℓ) ∧
        (∀ (x : GPhNGIDiffusion.OccupationCLT.E d) (t : ℝ≥0), Integrable (fun ω => V (X x t ω) ^ ℓ) P ∧
          ∫ ω, V (X x t ω) ^ ℓ ∂P ≤
            Real.exp (-c₁ * t) * V x ^ ℓ + cℓ / c₁ * (1 - Real.exp (-c₁ * t))) ∧
        ∀ μ : Measure (GPhNGIDiffusion.OccupationCLT.E d), IsProbabilityMeasure μ →
          GPhNGIDiffusion.OccupationCLT.IsInvariant P X μ →
          ∫⁻ y, ENNReal.ofReal (V y ^ ℓ) ∂μ ≤ ENNReal.ofReal (cℓ / c₁) ∧
          ∫⁻ y, ‖y‖ₑ ^ (2 * ℓ) ∂μ ≤ ENNReal.ofReal (cℓ / (c₁ * a ^ ℓ)) :=
  GPhNGIDiffusion.OccupationCLT.LA1.lemma_A_1_moments_proof M P B X hX
