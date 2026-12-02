-- Prove2me | solution 1 for GPhNGIDiffusion.OccupationCLT.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:22:03.713899+00:00
-- url     : https://prove2.me/submissions/29c1e5e6-d452-4818-be07-b3e84b638b78

import Mathlib
import Definitions.hex_bc.hex_73.Def_GPhNGIDiffusion_OccupationCLT_Jacobian
import Definitions.hex_de.hex_7b.Def_GPhNGIDiffusion_OccupationCLT_Diffusion
import Definitions.hex_71.hex_b3.Def_GPhNGIDiffusion_OccupationCLT_Mollified
import Theorems.hex_3b.hex_7c.Thm_GPhNGIDiffusion_OccupationCLT_hyperplane_time_null
import Theorems.hex_5c.hex_9e.Thm_GPhNGIDiffusion_OccupationCLT_eq_3_4
import Theorems.hex_64.hex_6b.Thm_GPhNGIDiffusion_OccupationCLT_eq_3_8_3_9

open MeasureTheory Filter Topology
open scoped NNReal Interval

namespace GPhNGIDiffusion.OccupationCLT.L35

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ}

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


lemma ii_bdd {F : Type*} [NormedAddCommGroup F] (g : ℝ → F) (a b : ℝ)
    (hg : AEStronglyMeasurable g (volume.restrict (Ι a b))) (C : ℝ)
    (hC : ∀ r ∈ Ι a b, ‖g r‖ ≤ C) : IntervalIntegrable g volume a b := by
  refine (intervalIntegrable_const (c := C)).mono_fun hg ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun r hr => ?_)
  exact (hC r hr).trans (le_abs_self C |>.trans (Real.norm_eq_abs C).symm.le)

/-- Integrability of `r ↦ A(r) J_{s,r}` on `[a, b] ⊆ [s, ∞)`. -/
lemma ii_comp (A : ℝ≥0 → E d →L[ℝ] E d) (hAm : Measurable fun r : ℝ => A r.toNNReal) (K : ℝ)
    (hA : ∀ r, ‖A r‖ ≤ K) (Js : ℝ → E d →L[ℝ] E d) (s : ℝ)
    (hc : ContinuousOn Js (Set.Ici s)) (a b : ℝ) (hsa : s ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun r : ℝ => (A r.toNNReal).comp (Js r)) volume a b := by
  have hsub : Set.Icc a b ⊆ Set.Ici s := fun r hr => le_trans hsa hr.1
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.mono hsub)
  have hsub2 : Ι a b ⊆ Set.Ici s := by
    rw [Set.uIoc_of_le hab]; exact fun r hr => le_trans hsa hr.1.le
  refine ii_bdd _ a b ?_ (K * C) ?_
  · have h1 : AEStronglyMeasurable (fun r : ℝ => A r.toNNReal) (volume.restrict (Ι a b)) :=
      hAm.aestronglyMeasurable
    have h2 : AEStronglyMeasurable Js (volume.restrict (Ι a b)) :=
      (hc.mono hsub2).aestronglyMeasurable measurableSet_uIoc
    exact (ContinuousLinearMap.compL ℝ (E d) (E d) (E d)).aestronglyMeasurable_comp₂ h1 h2
  · intro r hr
    have hr' : r ∈ Set.Icc a b := by
      rw [Set.uIoc_of_le hab] at hr; exact ⟨hr.1.le, hr.2⟩
    calc ‖(A r.toNNReal).comp (Js r)‖ ≤ ‖A r.toNNReal‖ * ‖Js r‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ K * C := by
          have hK : 0 ≤ K := (norm_nonneg _).trans (hA 0)
          gcongr
          · exact hA _
          · exact hC r hr'

/-- Grönwall estimate for the difference of two propagators. -/
lemma prop_diff (A A' : ℝ≥0 → E d →L[ℝ] E d) (J J' : ℝ≥0 → ℝ≥0 → E d →L[ℝ] E d)
    (hJ : IsPropagator A J) (hJ' : IsPropagator A' J') (K : ℝ) (hK : 0 ≤ K)
    (hA : ∀ r, ‖A r‖ ≤ K) (hA' : ∀ r, ‖A' r‖ ≤ K)
    (hJ'b : ∀ s t : ℝ≥0, s ≤ t → ‖J' s t‖ ≤ Real.exp (K * ((t : ℝ) - s)))
    (hAm : Measurable fun r : ℝ => A r.toNNReal) (hA'm : Measurable fun r : ℝ => A' r.toNNReal)
    (s t : ℝ≥0) (hst : s ≤ t) :
    ‖J s t - J' s t‖ ≤ (∫ r in (s : ℝ)..(t : ℝ), ‖A r.toNNReal - A' r.toNNReal‖) *
      Real.exp (K * ((t : ℝ) - s)) * Real.exp (K * ((t : ℝ) - s)) := by
  obtain ⟨hc, heq⟩ := hJ s
  obtain ⟨hc', heq'⟩ := hJ' s
  set D : ℝ → ℝ := fun r => ‖A r.toNNReal - A' r.toNNReal‖ with hD
  have hDm : Measurable D := (hAm.sub hA'm).norm
  have hDb : ∀ r, ‖D r‖ ≤ 2 * K := by
    intro r
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    calc D r ≤ ‖A r.toNNReal‖ + ‖A' r.toNNReal‖ := norm_sub_le _ _
      _ ≤ 2 * K := by linarith [hA r.toNNReal, hA' r.toNNReal]
  set w : ℝ → ℝ := fun r => D r * Real.exp (K * (r - s)) with hw
  have hwm : Measurable w := hDm.mul (by fun_prop)
  have hwnn : ∀ r, 0 ≤ w r := fun r => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have hwii : ∀ a b : ℝ, IntervalIntegrable w volume a b := by
    intro a b
    have hcont : ContinuousOn (fun r : ℝ => Real.exp (K * (r - s))) (Set.uIcc a b) := by fun_prop
    exact (ii_bdd D a b hDm.aestronglyMeasurable (2 * K) (fun r _ => hDb r)).mul_continuousOn
      hcont
  set v : ℝ → ℝ := fun τ => ‖J s (max ((s : ℝ) + τ) s).toNNReal -
      J' s (max ((s : ℝ) + τ) s).toNNReal‖ with hv
  have hvc : Continuous v := by
    have hm : Continuous (fun τ : ℝ => max ((s : ℝ) + τ) s) := by fun_prop
    have h1 : Continuous (fun τ : ℝ => J s (max ((s : ℝ) + τ) s).toNNReal) :=
      hc.comp_continuous hm (fun τ => Set.mem_Ici.2 (le_max_right _ _))
    have h2 : Continuous (fun τ : ℝ => J' s (max ((s : ℝ) + τ) s).toNNReal) :=
      hc'.comp_continuous hm (fun τ => Set.mem_Ici.2 (le_max_right _ _))
    exact continuous_norm.comp (h1.sub h2)
  have hvr : ∀ r : ℝ, (s : ℝ) ≤ r → ‖J s r.toNNReal - J' s r.toNNReal‖ = v (r - s) := by
    intro r hr
    simp only [hv]
    rw [add_sub_cancel, max_eq_left hr]
  set α : ℝ → ℝ := fun τ => ∫ r in (s : ℝ)..(s + τ), w r with hα
  have hαm : MonotoneOn α (Set.Ici 0) := by
    intro a ha b hb hab
    simp only [hα]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hwii (s : ℝ) (s + a))
      (hwii (s + a) (s + b))]
    have : 0 ≤ ∫ r in ((s : ℝ) + a)..(s + b), w r :=
      intervalIntegral.integral_nonneg (by linarith) fun r _ => hwnn r
    linarith
  have hmain : ∀ τ, 0 ≤ τ → v τ ≤ α τ + K * ∫ r in (0:ℝ)..τ, v r := by
    intro τ hτ
    have hsτ : (s : ℝ) ≤ s + τ := by linarith
    have hnn : (0 : ℝ) ≤ s + τ := by positivity
    have hle' : s ≤ ((s : ℝ) + τ).toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hnn]; exact hsτ
    have hJe := heq ((s : ℝ) + τ).toNNReal hle'
    have hJe' := heq' ((s : ℝ) + τ).toNNReal hle'
    rw [Real.coe_toNNReal _ hnn] at hJe hJe'
    have hvτ : v τ = ‖J s ((s : ℝ) + τ).toNNReal - J' s ((s : ℝ) + τ).toNNReal‖ := by
      simp only [hv]; rw [max_eq_left hsτ]
    have hi1 := ii_comp A hAm K hA (fun r : ℝ => J s r.toNNReal) s hc s (s + τ) le_rfl hsτ
    have hi2 := ii_comp A' hA'm K hA' (fun r : ℝ => J' s r.toNNReal) s hc' s (s + τ) le_rfl hsτ
    have hdiff : J s ((s : ℝ) + τ).toNNReal - J' s ((s : ℝ) + τ).toNNReal =
        ∫ r in (s : ℝ)..(s + τ), ((A r.toNNReal).comp (J s r.toNNReal) -
          (A' r.toNNReal).comp (J' s r.toNNReal)) := by
      rw [hJe, hJe', intervalIntegral.integral_sub hi1 hi2]; abel
    have hgi : IntervalIntegrable (fun r : ℝ => K * v (r - s) + w r) volume (s : ℝ) (s + τ) :=
      ((continuous_const.mul (hvc.comp (continuous_id.sub continuous_const))).intervalIntegrable
        _ _).add (hwii _ _)
    have hle := intervalIntegral.norm_integral_le_of_norm_le hsτ
      (f := fun r : ℝ => (A r.toNNReal).comp (J s r.toNNReal) -
          (A' r.toNNReal).comp (J' s r.toNNReal))
      (g := fun r : ℝ => K * v (r - s) + w r)
      (Eventually.of_forall fun r hr => by
        have hsr : s ≤ r.toNNReal := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith [hr.1, s.2])]
          exact hr.1.le
        have hsr' : (s : ℝ) ≤ r := hr.1.le
        have hr0 : (0 : ℝ) ≤ r := le_trans s.2 hsr'
        have hJ'r := hJ'b s r.toNNReal hsr
        rw [Real.coe_toNNReal _ hr0] at hJ'r
        have hsplit : (A r.toNNReal).comp (J s r.toNNReal) - (A' r.toNNReal).comp (J' s r.toNNReal) =
            (A r.toNNReal).comp (J s r.toNNReal - J' s r.toNNReal) +
              (A r.toNNReal - A' r.toNNReal).comp (J' s r.toNNReal) := by
          rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]; abel
        rw [hsplit]
        calc ‖(A r.toNNReal).comp (J s r.toNNReal - J' s r.toNNReal) +
              (A r.toNNReal - A' r.toNNReal).comp (J' s r.toNNReal)‖
            ≤ ‖(A r.toNNReal).comp (J s r.toNNReal - J' s r.toNNReal)‖ +
              ‖(A r.toNNReal - A' r.toNNReal).comp (J' s r.toNNReal)‖ := norm_add_le _ _
          _ ≤ ‖A r.toNNReal‖ * ‖J s r.toNNReal - J' s r.toNNReal‖ +
              ‖A r.toNNReal - A' r.toNNReal‖ * ‖J' s r.toNNReal‖ :=
              add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
                (ContinuousLinearMap.opNorm_comp_le _ _)
          _ ≤ K * v (r - s) + w r := by
              rw [hvr r hsr']
              refine add_le_add (mul_le_mul_of_nonneg_right (hA _) (norm_nonneg _)) ?_
              exact mul_le_mul_of_nonneg_left hJ'r (norm_nonneg _)) hgi
    have hsub : (∫ r in (s : ℝ)..(s + τ), (K * v (r - s) + w r)) =
        α τ + K * ∫ r in (0:ℝ)..τ, v r := by
      have hii1 : IntervalIntegrable (fun r : ℝ => K * v (r - s)) volume (s : ℝ) (s + τ) :=
        (continuous_const.mul (hvc.comp (continuous_id.sub continuous_const))).intervalIntegrable
          _ _
      rw [intervalIntegral.integral_add hii1 (hwii _ _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right]
      simp only [sub_self, add_sub_cancel_left, hα]
      ring
    calc v τ = _ := hvτ
      _ = _ := by rw [hdiff]
      _ ≤ _ := hle
      _ = _ := hsub
  have hT : (0:ℝ) ≤ (t : ℝ) - s := by have : (s : ℝ) ≤ t := hst; linarith
  have hg := gronwall_int hK hvc hαm hmain ((t : ℝ) - s) hT
  have hvt : v ((t : ℝ) - s) = ‖J s t - J' s t‖ := by
    simp only [hv]
    rw [add_sub_cancel, max_eq_left (show (s : ℝ) ≤ t from hst), Real.toNNReal_coe]
  have hαt : α ((t : ℝ) - s) ≤ (∫ r in (s : ℝ)..(t : ℝ), D r) * Real.exp (K * ((t : ℝ) - s)) := by
    simp only [hα, add_sub_cancel]
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_on (show (s : ℝ) ≤ t from hst) (hwii _ _)
      ((ii_bdd D _ _ hDm.aestronglyMeasurable (2 * K) (fun r _ => hDb r)).mul_const _)
      fun r hr => ?_
    simp only [hw]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hr.2]) hK)
  rw [hvt] at hg
  calc ‖J s t - J' s t‖ ≤ α ((t : ℝ) - s) * Real.exp (K * ((t : ℝ) - s)) := hg
    _ ≤ _ := mul_le_mul_of_nonneg_right hαt (Real.exp_pos _).le

end GPhNGIDiffusion.OccupationCLT.L35


open MeasureTheory Filter Topology

namespace DiffWork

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

end DiffWork


open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open GPhNGIDiffusion.OccupationCLT

namespace DiffWork

variable {d : ℕ}

lemma abs_eDot_le (x : E d) : |eDot x| ≤ d * ‖x‖ := by
  unfold eDot
  calc |∑ i, x i| ≤ ∑ i, |x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, ‖x‖ := by
        gcongr with i
        exact (Real.norm_eq_abs (x i)).symm ▸ PiLp.norm_apply_le x i
    _ = d * ‖x‖ := by simp

lemma eDot_sub (x y : E d) : eDot (x - y) = eDot x - eDot y := by
  simp [eDot, Finset.sum_sub_distrib]

lemma rho_cont (ε : ℝ) (hε : 0 < ε) : Continuous (rho ε) := by
  set q : ℝ → ℝ := fun y => 3 * ε / 16 - y ^ 4 / (16 * ε ^ 3) + 3 * y ^ 2 / (8 * ε) + y / 2
    with hq
  have hinner : Continuous (fun y : ℝ => if y ≤ ε then q y else y) := by
    refine Continuous.if_le (by fun_prop) continuous_id continuous_id continuous_const ?_
    intro y hy
    subst hy
    simp only [hq]
    field_simp
    ring
  have hall : Continuous (fun y : ℝ => if -ε ≤ y then (if y ≤ ε then q y else y) else 0) := by
    refine Continuous.if_le hinner continuous_const continuous_const continuous_id ?_
    intro y hy
    subst hy
    have : -ε ≤ ε := by linarith
    simp only [this, if_true, hq]
    field_simp
    ring
  have : rho ε = fun y => if -ε ≤ y then (if y ≤ ε then q y else y) else 0 := by
    funext y
    unfold rho
    by_cases h1 : y < -ε
    · have : ¬ (-ε ≤ y) := by linarith
      simp [h1, this]
    · have h1' : -ε ≤ y := by linarith
      by_cases h2 : ε < y
      · have : ¬ (y ≤ ε) := by linarith
        simp [h1, h2, h1', this]
      · have h2' : y ≤ ε := by linarith
        simp [h1, h2, h1', h2', hq]
  rw [this]
  exact hall

lemma rho_abs_le (ε y : ℝ) (hε : ε ∈ Set.Ioo (0:ℝ) 1) : |rho ε y| ≤ |y| + 2 := by
  obtain ⟨h0, h1⟩ := hε
  unfold rho
  split_ifs with ha hb
  · simp; positivity
  · linarith [le_abs_self y]
  · push Not at ha hb
    have hy : |y| ≤ ε := abs_le.2 ⟨ha, hb⟩
    have hy4 : y ^ 4 ≤ ε ^ 4 := by
      have := pow_le_pow_left₀ (abs_nonneg y) hy 4
      rwa [pow_abs, abs_of_nonneg (by positivity)] at this
    have hy2 : y ^ 2 ≤ ε ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg y) hy 2
      rwa [pow_abs, abs_of_nonneg (by positivity)] at this
    have e1 : y ^ 4 / (16 * ε ^ 3) ≤ ε / 16 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have e2 : 3 * y ^ 2 / (8 * ε) ≤ 3 * ε / 8 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have e3 : 0 ≤ y ^ 4 / (16 * ε ^ 3) := by positivity
    have e4 : 0 ≤ 3 * y ^ 2 / (8 * ε) := by positivity
    rw [abs_le]
    constructor <;> nlinarith [abs_nonneg y, abs_le.1 hy]

lemma rho_sub_le (ε y : ℝ) (hε : ε ∈ Set.Ioo (0:ℝ) 1) : |rho ε y - max y 0| ≤ 3 * ε := by
  obtain ⟨h0, h1⟩ := hε
  unfold rho
  split_ifs with ha hb
  · rw [max_eq_right (by linarith)]; simp; positivity
  · rw [max_eq_left (by linarith)]; simp; positivity
  · push Not at ha hb
    have hy : |y| ≤ ε := abs_le.2 ⟨ha, hb⟩
    have hy4 : y ^ 4 ≤ ε ^ 4 := by
      have := pow_le_pow_left₀ (abs_nonneg y) hy 4
      rwa [pow_abs, abs_of_nonneg (by positivity)] at this
    have hy2 : y ^ 2 ≤ ε ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg y) hy 2
      rwa [pow_abs, abs_of_nonneg (by positivity)] at this
    have e1 : y ^ 4 / (16 * ε ^ 3) ≤ ε / 16 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have e2 : 3 * y ^ 2 / (8 * ε) ≤ 3 * ε / 8 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have e3 : 0 ≤ y ^ 4 / (16 * ε ^ 3) := by positivity
    have e4 : 0 ≤ 3 * y ^ 2 / (8 * ε) := by positivity
    have hm1 : max y 0 ≤ ε := max_le hb h0.le
    have hm2 : 0 ≤ max y 0 := le_max_right _ _
    rw [abs_le]
    constructor <;> nlinarith [abs_le.1 hy]

/-- The vector `(R − αI)p`. -/
noncomputable def v0 (M : Model d) : E d := mat (M.R - M.α • 1) M.pE

noncomputable def A0 (M : Model d) : ℝ := |M.β| * ‖M.pE‖ + 2 * ‖v0 M‖

noncomputable def L1 (M : Model d) : ℝ := ‖mat M.R‖ + d * ‖v0 M‖

lemma A0_nonneg (M : Model d) : 0 ≤ A0 M := by unfold A0; positivity

lemma L1_nonneg (M : Model d) : 0 ≤ L1 M := by unfold L1; positivity

lemma g_eq (M : Model d) (y : E d) :
    M.g y = -(M.β • M.pE) - mat M.R y + max (eDot y) 0 • v0 M := rfl

lemma gEps_eq (M : Model d) (ε : ℝ) (y : E d) :
    M.gEps ε y = -(M.β • M.pE) - mat M.R y + rho ε (eDot y) • v0 M := rfl

lemma growth_aux (M : Model d) (y : E d) (c : ℝ) (hc : |c| ≤ |eDot y| + 2) :
    ‖-(M.β • M.pE) - mat M.R y + c • v0 M‖ ≤ A0 M + L1 M * ‖y‖ := by
  have h1 : ‖-(M.β • M.pE)‖ = |M.β| * ‖M.pE‖ := by rw [norm_neg, norm_smul, Real.norm_eq_abs]
  have h2 : ‖mat M.R y‖ ≤ ‖mat M.R‖ * ‖y‖ := (mat M.R).le_opNorm y
  have h3 : ‖c • v0 M‖ = |c| * ‖v0 M‖ := by rw [norm_smul, Real.norm_eq_abs]
  have he := abs_eDot_le y
  have hv : 0 ≤ ‖v0 M‖ := norm_nonneg _
  have h4 : |c| * ‖v0 M‖ ≤ (d * ‖y‖ + 2) * ‖v0 M‖ :=
    mul_le_mul_of_nonneg_right (by linarith) hv
  calc ‖-(M.β • M.pE) - mat M.R y + c • v0 M‖
      ≤ ‖-(M.β • M.pE)‖ + ‖mat M.R y‖ + ‖c • v0 M‖ := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact norm_sub_le _ _
    _ ≤ A0 M + L1 M * ‖y‖ := by
        rw [h1, h3]; unfold A0 L1; nlinarith

lemma g_growth (M : Model d) (y : E d) : ‖M.g y‖ ≤ A0 M + L1 M * ‖y‖ := by
  rw [g_eq]
  apply growth_aux
  rcases le_total (eDot y) 0 with h | h
  · rw [max_eq_right h]; simp; positivity
  · rw [max_eq_left h]; linarith [le_abs_self (eDot y)]

lemma gEps_growth (M : Model d) (ε : ℝ) (hε : ε ∈ Set.Ioo (0:ℝ) 1) (y : E d) :
    ‖M.gEps ε y‖ ≤ A0 M + L1 M * ‖y‖ := by
  rw [gEps_eq]
  exact growth_aux M y _ (rho_abs_le ε _ hε)

lemma g_lip (M : Model d) (y z : E d) : ‖M.g y - M.g z‖ ≤ L1 M * ‖y - z‖ := by
  have : M.g y - M.g z = -(mat M.R (y - z)) + (max (eDot y) 0 - max (eDot z) 0) • v0 M := by
    rw [g_eq, g_eq, map_sub, sub_smul]; abel
  rw [this]
  have h2 : ‖mat M.R (y - z)‖ ≤ ‖mat M.R‖ * ‖y - z‖ := (mat M.R).le_opNorm _
  have h3 : |max (eDot y) 0 - max (eDot z) 0| ≤ d * ‖y - z‖ := by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [← eDot_sub]; exact abs_eDot_le _
  have hv : 0 ≤ ‖v0 M‖ := norm_nonneg _
  calc _ ≤ ‖-(mat M.R (y - z))‖ + ‖(max (eDot y) 0 - max (eDot z) 0) • v0 M‖ := norm_add_le _ _
    _ = ‖mat M.R (y - z)‖ + |max (eDot y) 0 - max (eDot z) 0| * ‖v0 M‖ := by
        rw [norm_neg, norm_smul, Real.norm_eq_abs]
    _ ≤ ‖mat M.R‖ * ‖y - z‖ + (d * ‖y - z‖) * ‖v0 M‖ := by gcongr
    _ = L1 M * ‖y - z‖ := by unfold L1; ring

lemma gEps_sub_g (M : Model d) (ε : ℝ) (hε : ε ∈ Set.Ioo (0:ℝ) 1) (y : E d) :
    ‖M.gEps ε y - M.g y‖ ≤ 3 * ε * ‖v0 M‖ := by
  have : M.gEps ε y - M.g y = (rho ε (eDot y) - max (eDot y) 0) • v0 M := by
    rw [gEps_eq, g_eq, sub_smul]; abel
  rw [this, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (rho_sub_le ε _ hε) (norm_nonneg _)

lemma g_cont (M : Model d) : Continuous M.g := by
  have he : Continuous (fun y : E d => eDot y) := by
    unfold eDot; fun_prop
  have : M.g = fun y => -(M.β • M.pE) - mat M.R y + max (eDot y) 0 • v0 M := rfl
  rw [this]
  exact ((continuous_const.sub (mat M.R).continuous).add
    ((he.max continuous_const).smul continuous_const))

lemma gEps_cont (M : Model d) (ε : ℝ) (hε : 0 < ε) : Continuous (M.gEps ε) := by
  have he : Continuous (fun y : E d => eDot y) := by
    unfold eDot; fun_prop
  have : M.gEps ε = fun y => -(M.β • M.pE) - mat M.R y + rho ε (eDot y) • v0 M := rfl
  rw [this]
  exact ((continuous_const.sub (mat M.R).continuous).add
    (((rho_cont ε hε).comp he).smul continuous_const))

end DiffWork

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open GPhNGIDiffusion.OccupationCLT

namespace DiffWork

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

lemma diff_bound (M : Model d) (B : ℝ≥0 → Ω → E d) (X Y : E d → ℝ≥0 → Ω → E d)
    (hX : IsSolution M.g M.σ B X) (ε : ℝ) (hε : ε ∈ Set.Ioo (0:ℝ) 1)
    (hY : IsSolution (M.gEps ε) M.σ B Y) (x : E d) (ω : Ω) (t : ℝ≥0) :
    ‖Y x t ω - X x t ω‖ ≤ ((t:ℝ) * (3 * ε * ‖v0 M‖)) * Real.exp (L1 M * t) := by
  obtain ⟨hXc, hXe⟩ := hX x ω
  obtain ⟨hYc, hYe⟩ := hY x ω
  set c : ℝ := 3 * ε * ‖v0 M‖ with hc
  have hc0 : 0 ≤ c := by have := hε.1; positivity
  set u : ℝ → ℝ := fun s => ‖Y x s.toNNReal ω - X x s.toNNReal ω‖ with hu
  have hXc' : Continuous (fun s : ℝ => X x s.toNNReal ω) := hXc.comp continuous_real_toNNReal
  have hYc' : Continuous (fun s : ℝ => Y x s.toNNReal ω) := hYc.comp continuous_real_toNNReal
  have huc : Continuous u := continuous_norm.comp (hYc'.sub hXc')
  have hgX : Continuous (fun s : ℝ => M.g (X x s.toNNReal ω)) := (g_cont M).comp hXc'
  have hgY : Continuous (fun s : ℝ => M.gEps ε (Y x s.toNNReal ω)) :=
    (gEps_cont M ε hε.1).comp hYc'
  have hαm : MonotoneOn (fun s : ℝ => s * c) (Set.Ici 0) := by
    intro s1 _ s2 _ h12
    exact mul_le_mul_of_nonneg_right h12 hc0
  have hL := L1_nonneg M
  have hmain : ∀ s, 0 ≤ s → u s ≤ s * c + L1 M * ∫ r in (0:ℝ)..s, u r := by
    intro s hs
    have h1 := hXe s.toNNReal
    have h2 := hYe s.toNNReal
    rw [Real.coe_toNNReal _ hs] at h1 h2
    have heq : Y x s.toNNReal ω - X x s.toNNReal ω =
        ∫ r in (0:ℝ)..s, (M.gEps ε (Y x r.toNNReal ω) - M.g (X x r.toNNReal ω)) := by
      rw [intervalIntegral.integral_sub (hgY.intervalIntegrable _ _) (hgX.intervalIntegrable _ _),
        h1, h2]
      abel
    have hcont : Continuous (fun r => c + L1 M * u r) := by fun_prop
    have hle := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun r => M.gEps ε (Y x r.toNNReal ω) - M.g (X x r.toNNReal ω))
      (g := fun r => c + L1 M * u r) (μ := volume) hs
      (Eventually.of_forall fun r _ => by
        have e1 := gEps_sub_g M ε hε (Y x r.toNNReal ω)
        have e2 := g_lip M (Y x r.toNNReal ω) (X x r.toNNReal ω)
        calc ‖M.gEps ε (Y x r.toNNReal ω) - M.g (X x r.toNNReal ω)‖
            = ‖(M.gEps ε (Y x r.toNNReal ω) - M.g (Y x r.toNNReal ω))
                + (M.g (Y x r.toNNReal ω) - M.g (X x r.toNNReal ω))‖ := by abel_nf
          _ ≤ _ := norm_add_le _ _
          _ ≤ c + L1 M * u r := add_le_add e1 e2)
      (hcont.intervalIntegrable _ _)
    have hcalc : (∫ r in (0:ℝ)..s, (c + L1 M * u r)) = s * c + L1 M * ∫ r in (0:ℝ)..s, u r := by
      rw [intervalIntegral.integral_add (f := fun _ => c) (g := fun r => L1 M * u r)
        intervalIntegrable_const
        ((continuous_const.mul huc).intervalIntegrable _ _), intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul]
      simp
    calc u s = ‖∫ r in (0:ℝ)..s, (M.gEps ε (Y x r.toNNReal ω) - M.g (X x r.toNNReal ω))‖ := by
          simp only [hu]; rw [heq]
      _ ≤ _ := hle
      _ = _ := hcalc
  have := gronwall_int hL huc hαm hmain t t.2
  simpa [hu] using this

end DiffWork

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open GPhNGIDiffusion.OccupationCLT


open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Interval

namespace GPhNGIDiffusion.OccupationCLT.L35

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ}

lemma eDot_cont' : Continuous (eDot : E d → ℝ) := by
  unfold eDot; fun_prop

lemma grad_eq_of_far (M : Model d) (ε : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (y y' : E d)
    (h : (0 < eDot y' ∧ ε < eDot y) ∨ (eDot y' < 0 ∧ eDot y < -ε)) :
    M.gradEps ε y = M.gradTilde y' := by
  have hd := eq_3_4 M ε hε
  simp only [Model.gradEps, Model.gradTilde]
  rw [(hd.2.2.2.2 y).fderiv]
  rcases h with h | h
  · rw [hd.2.2.2.1 _ h.2, if_pos h.1]
  · rw [hd.2.2.1 _ h.2, if_neg (not_lt.2 h.1.le)]

lemma gradTilde_meas (M : Model d) : Measurable (M.gradTilde) := by
  have : M.gradTilde = fun x => -mat M.R + (if 0 < eDot x then (1 : ℝ) else 0) • mat M.Q := by
    funext x; rfl
  rw [this]
  refine measurable_const.add (Measurable.smul_const ?_ _)
  exact Measurable.ite (measurableSet_lt measurable_const eDot_cont'.measurable)
    measurable_const measurable_const

theorem lemma35 (M : Model d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X)
    (Xε : ℝ → E d → ℝ≥0 → Ω → E d)
    (hXε : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, IsSolution (M.gEps ε) M.σ B (Xε ε))
    (Jε : ℝ → E d → ℝ≥0 → ℝ≥0 → Ω → (E d →L[ℝ] E d))
    (hJε : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ x ω,
      IsPropagator (fun r => M.gradEps ε (Xε ε x r ω)) (fun s t => Jε ε x s t ω))
    (J : E d → ℝ≥0 → ℝ≥0 → Ω → (E d →L[ℝ] E d))
    (hJ : ∀ x ω, IsPropagator (fun r => M.gradTilde (X x r ω)) (fun s t => J x s t ω)) :
    ∀ x : E d, ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ t →
      Tendsto (fun ε : ℝ => ‖Jε ε x s t ω - J x s t ω‖) (𝓝[>] 0) (𝓝 0) := by
  intro x
  have hsol := hX.2.2
  have hb := eq_3_8_3_9 M
  have hCop : 0 ≤ M.Cop := (norm_nonneg _).trans (hb.2.1 0)
  filter_upwards [hyperplane_time_null M P B X hX x] with ω hω
  intro s t hst
  have hst' : (s : ℝ) ≤ t := hst
  set E0 := Real.exp (M.Cop * ((t : ℝ) - s)) with hE0
  set F : ℝ → ℝ → ℝ := fun ε r =>
    ‖M.gradEps ε (Xε ε x r.toNNReal ω) - M.gradTilde (X x r.toNNReal ω)‖ with hF
  have hXc : Continuous fun r : ℝ => X x r.toNNReal ω :=
    (hsol x ω).1.comp continuous_real_toNNReal
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT (by norm_num)
  have hmeasA : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      Measurable fun r : ℝ => M.gradEps ε (Xε ε x r.toNNReal ω) := by
    intro ε hε
    have hXεc : Continuous fun r : ℝ => Xε ε x r.toNNReal ω :=
      ((hXε ε hε) x ω).1.comp continuous_real_toNNReal
    exact (measurable_fderiv ℝ (M.gEps ε)).comp hXεc.measurable
  have hmeasA' : Measurable fun r : ℝ => M.gradTilde (X x r.toNNReal ω) :=
    (gradTilde_meas M).comp hXc.measurable
  -- Step 1: Grönwall bound for each `ε`
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖Jε ε x s t ω - J x s t ω‖ ≤ (∫ r in (s : ℝ)..(t : ℝ), F ε r) * E0 * E0 := by
    filter_upwards [hev] with ε hε
    exact prop_diff (fun r => M.gradEps ε (Xε ε x r ω)) (fun r => M.gradTilde (X x r ω))
      (fun s t => Jε ε x s t ω) (fun s t => J x s t ω) (hJε ε hε x ω) (hJ x ω) M.Cop hCop
      (fun r => hb.1 ε hε _) (fun r => hb.2.1 _)
      (fun s t h => hb.2.2.2 (fun r => X x r ω) (fun s t => J x s t ω) (hJ x ω) s t h)
      (hmeasA ε hε) hmeasA' s t hst
  -- Step 2: dominated convergence
  have hnull : ∀ᵐ r ∂(volume : Measure ℝ), r ∉ {r : ℝ | 0 ≤ r ∧ eDot (X x r.toNNReal ω) = 0} :=
    measure_eq_zero_iff_ae_notMem.1 hω
  have hDCT : Tendsto (fun ε => ∫ r in (s : ℝ)..(t : ℝ), F ε r) (𝓝[>] 0)
      (𝓝 (∫ r in (s : ℝ)..(t : ℝ), (0 : ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => 2 * M.Cop) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [hev] with ε hε
      exact ((hmeasA ε hε).sub hmeasA').norm.aestronglyMeasurable
    · filter_upwards [hev] with ε hε
      refine Eventually.of_forall fun r _ => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      calc F ε r ≤ ‖M.gradEps ε (Xε ε x r.toNNReal ω)‖ + ‖M.gradTilde (X x r.toNNReal ω)‖ :=
            norm_sub_le _ _
        _ ≤ 2 * M.Cop := by linarith [hb.1 ε hε (Xε ε x r.toNNReal ω), hb.2.1 (X x r.toNNReal ω)]
    · filter_upwards [hnull] with r hr hrI
      rw [Set.uIoc_of_le hst'] at hrI
      have hr0 : 0 ≤ r := le_trans s.2 hrI.1.le
      set y := eDot (X x r.toNNReal ω) with hy
      have hy0 : y ≠ 0 := fun h => hr ⟨hr0, h⟩
      set c1 : ℝ := d * (((r.toNNReal : ℝ) * (3 * ‖DiffWork.v0 M‖)) *
        Real.exp (DiffWork.L1 M * r.toNNReal)) with hc1
      have hc10 : 0 ≤ c1 := by positivity
      have hclose : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
          |eDot (Xε ε x r.toNNReal ω) - y| ≤ ε * c1 := by
        intro ε hε
        have h1 := DiffWork.diff_bound M B X (Xε ε) hsol ε hε (hXε ε hε) x ω r.toNNReal
        have h2 := DiffWork.abs_eDot_le (Xε ε x r.toNNReal ω - X x r.toNNReal ω)
        rw [DiffWork.eDot_sub] at h2
        calc |eDot (Xε ε x r.toNNReal ω) - y| ≤ d * ‖Xε ε x r.toNNReal ω - X x r.toNNReal ω‖ := h2
          _ ≤ d * (((r.toNNReal : ℝ) * (3 * ε * ‖DiffWork.v0 M‖)) *
              Real.exp (DiffWork.L1 M * r.toNNReal)) :=
              mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d)
          _ = ε * c1 := by rw [hc1]; ring
      have hpos : 0 < |y| / (c1 + 1) := div_pos (abs_pos.2 hy0) (by linarith)
      have hev2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo (0 : ℝ) (min 1 (|y| / (c1 + 1))) :=
        Ioo_mem_nhdsGT (lt_min one_pos hpos)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev2] with ε hε
      have hε1 : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
      have hεy : ε * (c1 + 1) < |y| := by
        have := lt_of_lt_of_le hε.2 (min_le_right _ _)
        rwa [lt_div_iff₀ (by linarith)] at this
      have hc := hclose ε hε1
      have heq : M.gradEps ε (Xε ε x r.toNNReal ω) = M.gradTilde (X x r.toNNReal ω) := by
        apply grad_eq_of_far M ε hε1
        rcases lt_or_gt_of_ne hy0 with hneg | hposy
        · right
          refine ⟨hneg, ?_⟩
          rw [abs_of_neg hneg] at hεy
          have := (abs_le.1 hc).2
          nlinarith
        · left
          refine ⟨hposy, ?_⟩
          rw [abs_of_pos hposy] at hεy
          have := (abs_le.1 hc).1
          nlinarith
      simp only [hF, heq, sub_self, norm_zero]
  rw [intervalIntegral.integral_zero] at hDCT
  have hlim : Tendsto (fun ε => (∫ r in (s : ℝ)..(t : ℝ), F ε r) * E0 * E0) (𝓝[>] 0) (𝓝 0) := by
    have := (hDCT.mul_const E0).mul_const E0
    simpa using this
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound hlim

end GPhNGIDiffusion.OccupationCLT.L35

open MeasureTheory Filter Topology
open scoped NNReal
open GPhNGIDiffusion.OccupationCLT

theorem solution {d : ℕ} (M : Model d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X)
    (Xε : ℝ → E d → ℝ≥0 → Ω → E d)
    (hXε : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, IsSolution (M.gEps ε) M.σ B (Xε ε))
    (Jε : ℝ → E d → ℝ≥0 → ℝ≥0 → Ω → (E d →L[ℝ] E d))
    (hJε : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ x ω,
      IsPropagator (fun r => M.gradEps ε (Xε ε x r ω)) (fun s t => Jε ε x s t ω))
    (J : E d → ℝ≥0 → ℝ≥0 → Ω → (E d →L[ℝ] E d))
    (hJ : ∀ x ω, IsPropagator (fun r => M.gradTilde (X x r ω)) (fun s t => J x s t ω)) :
    ∀ x : E d, ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ t →
      Tendsto (fun ε : ℝ => ‖Jε ε x s t ω - J x s t ω‖) (𝓝[>] 0) (𝓝 0) :=
  GPhNGIDiffusion.OccupationCLT.L35.lemma35 M P B X hX Xε hXε Jε hJε J hJ
