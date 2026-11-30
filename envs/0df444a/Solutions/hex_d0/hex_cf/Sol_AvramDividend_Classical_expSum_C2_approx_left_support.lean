-- Prove2me | solution 1 for AvramDividend.Classical.expSum_C2_approx_left_support
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:45:14.702708+00:00
-- url     : https://prove2.me/submissions/c6686eeb-3243-4678-9a6a-1f2f15ddbe28

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy

section
open MeasureTheory Set
open scoped NNReal ENNReal

namespace AD3
open AvramDividend.Classical

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

noncomputable def expSum {N : ℕ} (a : Fin (N + 1) → ℝ) (y : ℝ) : ℝ :=
  ∑ k : Fin (N + 1), a k * Real.exp ((k : ℕ) * y)

noncomputable def expSumL (X : SpectrallyNegativeLevy P 𝓕) (q : ℝ) {N : ℕ}
    (a : Fin (N + 1) → ℝ) (y : ℝ) : ℝ :=
  ∑ k : Fin (N + 1), a k * (X.ψ ((k : ℕ) : ℝ) - q) * Real.exp ((k : ℕ) * y)

noncomputable def linExt (g : ℝ → ℝ) (M s : ℝ) (y : ℝ) : ℝ :=
  if y ≤ M then g y else g M + s * (y - M)

def GoodW (X : SpectrallyNegativeLevy P 𝓕) (q : ℝ) (w : ℝ → ℝ) (C : ℝ) : Prop :=
  ContinuousOn w (Ici 0) ∧ w 0 = 0 ∧ (∀ y < 0, w y = 0) ∧ ContDiffOn ℝ 2 w (Ioi 0) ∧
    (∀ y : ℝ, 0 < y → 1 ≤ deriv w y) ∧
    (∀ y : ℝ, 0 < y → y < C → X.generator w y - q * w y ≤ 0)

end AD3

namespace AD3

theorem expSum_contDiff {N : ℕ} (a : Fin (N + 1) → ℝ) : ContDiff ℝ 2 (expSum a) := by
  unfold expSum
  apply ContDiff.sum
  intro k _
  exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

end AD3
end


section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AD3
open AvramDividend.Classical

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

namespace ApproxAux

lemma deriv_eq_zero_of_lt {F : ℝ → ℝ} {R : ℝ} (hR : ∀ y ≤ R, F y = 0) {y : ℝ} (hy : y < R) :
    deriv F y = 0 := by
  have h : F =ᶠ[𝓝 y] fun _ => (0:ℝ) := by
    filter_upwards [Iio_mem_nhds hy] with z hz using hR z (le_of_lt hz)
  rw [h.deriv_eq]; simp

lemma deriv2_eq_zero_of_lt {F : ℝ → ℝ} {R : ℝ} (hR : ∀ y ≤ R, F y = 0) {y : ℝ} (hy : y < R) :
    deriv (deriv F) y = 0 := by
  have h : deriv F =ᶠ[𝓝 y] fun _ => (0:ℝ) := by
    filter_upwards [Iio_mem_nhds hy] with z hz using deriv_eq_zero_of_lt hR hz
  rw [h.deriv_eq]; simp

lemma hasDerivAt_G0 {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {R : ℝ} (hR : ∀ y ≤ R, F y = 0) (u : ℝ) :
    HasDerivAt (fun v : ℝ => if v ≤ 0 then 0 else F (Real.log v))
      (if u ≤ 0 then 0 else deriv F (Real.log u) / u) u := by
  by_cases hu : u ≤ 0
  · rw [if_pos hu]
    have hE : (fun v : ℝ => if v ≤ 0 then 0 else F (Real.log v)) =ᶠ[𝓝 u] fun _ => (0:ℝ) := by
      filter_upwards [Iio_mem_nhds (lt_of_le_of_lt hu (Real.exp_pos R))] with v hv
      split_ifs with h
      · rfl
      · push Not at h
        exact hR _ (le_of_lt ((Real.log_lt_iff_lt_exp h).2 hv))
    exact (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq hE
  · push Not at hu
    rw [if_neg (not_le.2 hu)]
    have hE : (fun v : ℝ => if v ≤ 0 then 0 else F (Real.log v)) =ᶠ[𝓝 u]
        fun v => F (Real.log v) := by
      filter_upwards [Ioi_mem_nhds hu] with v hv
      rw [if_neg (not_le.2 hv)]
    have hd : HasDerivAt (fun v => F (Real.log v)) (deriv F (Real.log u) * u⁻¹) u :=
      ((hF.differentiable (by norm_num)).differentiableAt.hasDerivAt).comp u
        (Real.hasDerivAt_log hu.ne')
    rw [div_eq_mul_inv]
    exact hd.congr_of_eventuallyEq hE

lemma hasDerivAt_G1 {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {R : ℝ} (hR : ∀ y ≤ R, F y = 0) (u : ℝ) :
    HasDerivAt (fun v : ℝ => if v ≤ 0 then 0 else deriv F (Real.log v) / v)
      (if u ≤ 0 then 0 else
        (iteratedDeriv 2 F (Real.log u) - deriv F (Real.log u)) / u ^ 2) u := by
  by_cases hu : u ≤ 0
  · rw [if_pos hu]
    have hE : (fun v : ℝ => if v ≤ 0 then 0 else deriv F (Real.log v) / v) =ᶠ[𝓝 u]
        fun _ => (0:ℝ) := by
      filter_upwards [Iio_mem_nhds (lt_of_le_of_lt hu (Real.exp_pos R))] with v hv
      split_ifs with h
      · rfl
      · push Not at h
        rw [deriv_eq_zero_of_lt hR ((Real.log_lt_iff_lt_exp h).2 hv), zero_div]
    exact (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq hE
  · push Not at hu
    rw [if_neg (not_le.2 hu)]
    have hE : (fun v : ℝ => if v ≤ 0 then 0 else deriv F (Real.log v) / v) =ᶠ[𝓝 u]
        fun v => deriv F (Real.log v) / v := by
      filter_upwards [Ioi_mem_nhds hu] with v hv
      rw [if_neg (not_le.2 hv)]
    have hdiff : Differentiable ℝ (deriv F) := by
      have := hF.differentiable_iteratedDeriv 1 (by norm_num)
      rwa [iteratedDeriv_one] at this
    have hd : HasDerivAt (fun v => deriv F (Real.log v)) (deriv (deriv F) (Real.log u) * u⁻¹) u :=
      (hdiff.differentiableAt.hasDerivAt).comp u (Real.hasDerivAt_log hu.ne')
    have hq := hd.div (hasDerivAt_id' u) hu.ne'
    have hval : (deriv (deriv F) (Real.log u) * u⁻¹ * u - deriv F (Real.log u) * 1) / u ^ 2 =
        (iteratedDeriv 2 F (Real.log u) - deriv F (Real.log u)) / u ^ 2 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      congr 1
      field_simp
    rw [hval] at hq
    exact hq.congr_of_eventuallyEq hE

lemma continuous_G2 {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {R : ℝ} (hR : ∀ y ≤ R, F y = 0) :
    Continuous (fun v : ℝ => if v ≤ 0 then 0 else
      (iteratedDeriv 2 F (Real.log v) - deriv F (Real.log v)) / v ^ 2) := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu : u ≤ 0
  · have hE : (fun v : ℝ => if v ≤ 0 then 0 else
        (iteratedDeriv 2 F (Real.log v) - deriv F (Real.log v)) / v ^ 2) =ᶠ[𝓝 u]
        fun _ => (0:ℝ) := by
      filter_upwards [Iio_mem_nhds (lt_of_le_of_lt hu (Real.exp_pos R))] with v hv
      split_ifs with h
      · rfl
      · push Not at h
        have hl : Real.log v < R := (Real.log_lt_iff_lt_exp h).2 hv
        rw [iteratedDeriv_succ, iteratedDeriv_one, deriv2_eq_zero_of_lt hR hl,
          deriv_eq_zero_of_lt hR hl]
        simp
    exact continuousAt_const.congr hE.symm
  · push Not at hu
    have hE : (fun v : ℝ => if v ≤ 0 then 0 else
        (iteratedDeriv 2 F (Real.log v) - deriv F (Real.log v)) / v ^ 2) =ᶠ[𝓝 u]
        fun v => (iteratedDeriv 2 F (Real.log v) - deriv F (Real.log v)) / v ^ 2 := by
      filter_upwards [Ioi_mem_nhds hu] with v hv
      rw [if_neg (not_le.2 hv)]
    have hc2 : Continuous (iteratedDeriv 2 F) := hF.continuous_iteratedDeriv 2 le_rfl
    have hc1 : Continuous (deriv F) := by
      have := hF.continuous_iteratedDeriv 1 (by norm_num)
      rwa [iteratedDeriv_one] at this
    have hlog : ContinuousAt Real.log u := Real.continuousAt_log hu.ne'
    have hc : ContinuousAt
        (fun v => (iteratedDeriv 2 F (Real.log v) - deriv F (Real.log v)) / v ^ 2) u :=
      ((hc2.continuousAt.comp hlog).sub (hc1.continuousAt.comp hlog)).div
        (continuousAt_id.pow 2) (pow_ne_zero 2 hu.ne')
    exact hc.congr hE.symm

end ApproxAux

theorem exists_expSum_C2_approx (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F) (R : ℝ)
    (hR : ∀ y ≤ R, F y = 0) (M η : ℝ) (hη : 0 < η) :
    ∃ (N : ℕ) (a : Fin (N + 1) → ℝ), ∀ y ≤ M,
      |F y - expSum a y| ≤ η ∧ |deriv F y - deriv (expSum a) y| ≤ η ∧
        |iteratedDeriv 2 F y - iteratedDeriv 2 (expSum a) y| ≤ η := by
  classical
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp M := ⟨_, rfl⟩
  have hEpos : 0 < E := hE ▸ Real.exp_pos M
  obtain ⟨G0, hG0⟩ : ∃ G : ℝ → ℝ, G = fun v : ℝ => if v ≤ 0 then 0 else F (Real.log v) :=
    ⟨_, rfl⟩
  obtain ⟨G1, hG1⟩ : ∃ G : ℝ → ℝ,
      G = fun v : ℝ => if v ≤ 0 then 0 else deriv F (Real.log v) / v := ⟨_, rfl⟩
  obtain ⟨G2, hG2⟩ : ∃ G : ℝ → ℝ, G = fun v : ℝ => if v ≤ 0 then 0 else
      (iteratedDeriv 2 F (Real.log v) - deriv F (Real.log v)) / v ^ 2 := ⟨_, rfl⟩
  have hd0 : ∀ u, HasDerivAt G0 (G1 u) u := by
    intro u; rw [hG0, hG1]; exact ApproxAux.hasDerivAt_G0 hF hR u
  have hd1 : ∀ u, HasDerivAt G1 (G2 u) u := by
    intro u; rw [hG1, hG2]; exact ApproxAux.hasDerivAt_G1 hF hR u
  have hc2 : Continuous G2 := by rw [hG2]; exact ApproxAux.continuous_G2 hF hR
  have hG0z : G0 0 = 0 := by rw [hG0]; simp
  have hG1z : G1 0 = 0 := by rw [hG1]; simp

  have hFid0 : ∀ y, F y = G0 (Real.exp y) := by
    intro y; rw [hG0]; simp only [not_le.2 (Real.exp_pos y), if_false, Real.log_exp]
  have hFid1 : ∀ y, deriv F y = G1 (Real.exp y) * Real.exp y := by
    intro y; rw [hG1]
    simp only [not_le.2 (Real.exp_pos y), if_false, Real.log_exp]
    field_simp
  have hFid2 : ∀ y, iteratedDeriv 2 F y =
      G2 (Real.exp y) * Real.exp y ^ 2 + G1 (Real.exp y) * Real.exp y := by
    intro y; rw [hG1, hG2]
    simp only [not_le.2 (Real.exp_pos y), if_false, Real.log_exp]
    field_simp
    ring

  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = η / (2 * E ^ 2 + 1) := ⟨_, rfl⟩
  have hεpos : 0 < ε := by rw [hε]; positivity
  have hεeq : ε * (2 * E ^ 2 + 1) = η := by rw [hε]; field_simp
  let G2map : C(Icc (0:ℝ) E, ℝ) := ⟨fun t => G2 t.1, hc2.comp continuous_subtype_val⟩
  obtain ⟨Q, hQ⟩ := exists_polynomial_near_continuousMap 0 E G2map ε hεpos
  have hQ_pt : ∀ t ∈ Icc (0 : ℝ) E, |Q.eval t - G2 t| ≤ ε := by
    intro t ht
    have hle := ContinuousMap.norm_coe_le_norm (Q.toContinuousMapOn (Icc 0 E) - G2map) ⟨t, ht⟩
    have hval : (Q.toContinuousMapOn (Icc 0 E) - G2map) ⟨t, ht⟩ = Q.eval t - G2 t := by
      simp [G2map, Polynomial.toContinuousMapOn]
    rw [hval, Real.norm_eq_abs] at hle
    exact le_of_lt (lt_of_le_of_lt hle hQ)

  set n := Q.natDegree with hn
  obtain ⟨P1, hP1def⟩ : ∃ P : Polynomial ℝ, P = ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (Q.coeff k / ((k : ℝ) + 1)) * Polynomial.X ^ (k + 1) := ⟨_, rfl⟩
  obtain ⟨P0, hP0def⟩ : ∃ P : Polynomial ℝ, P = ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (Q.coeff k / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * Polynomial.X ^ (k + 2) :=
    ⟨_, rfl⟩
  have hP1 : Polynomial.derivative P1 = Q := by
    conv_rhs => rw [Q.as_sum_range_C_mul_X_pow]
    rw [hP1def, map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Polynomial.derivative_C_mul_X_pow, Nat.add_sub_cancel]
    congr 2
    push_cast
    field_simp
  have hP0 : Polynomial.derivative P0 = P1 := by
    rw [hP1def, hP0def, map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Polynomial.derivative_C_mul_X_pow, show k + 2 - 1 = k + 1 by omega]
    congr 2
    push_cast
    field_simp
  have hP1z : P1.eval 0 = 0 := by
    rw [hP1def, Polynomial.eval_finsetSum]
    exact Finset.sum_eq_zero fun k _ => by simp
  have hP0z : P0.eval 0 = 0 := by
    rw [hP0def, Polynomial.eval_finsetSum]
    exact Finset.sum_eq_zero fun k _ => by simp

  have hD1 : ∀ u ∈ Icc (0:ℝ) E, |G1 u - P1.eval u| ≤ ε * u := by
    intro u hu
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun v => G1 v - P1.eval v)
      (f' := fun v => G2 v - Q.eval v) (C := ε)
      (fun x _ => ((hd1 x).sub (by simpa [hP1] using P1.hasDerivAt x)).hasDerivWithinAt)
      (fun x hx => by
        rw [Real.norm_eq_abs, abs_sub_comm]; exact hQ_pt x (Ico_subset_Icc_self hx)) u hu
    simpa [hP1z, hG1z, Real.norm_eq_abs] using h
  have hD0 : ∀ u ∈ Icc (0:ℝ) E, |G0 u - P0.eval u| ≤ ε * E * u := by
    intro u hu
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun v => G0 v - P0.eval v)
      (f' := fun v => G1 v - P1.eval v) (C := ε * E)
      (fun x _ => ((hd0 x).sub (by simpa [hP0] using P0.hasDerivAt x)).hasDerivWithinAt)
      (fun x hx => by
        rw [Real.norm_eq_abs]
        have hx' := Ico_subset_Icc_self hx
        exact (hD1 x hx').trans
          (mul_le_mul_of_nonneg_left hx'.2 hεpos.le)) u hu
    simpa [hP0z, hG0z, Real.norm_eq_abs] using h

  set N := P0.natDegree with hN
  refine ⟨N, fun k => P0.coeff k, ?_⟩
  have hexp : expSum (fun k : Fin (N + 1) => P0.coeff k) = fun y => P0.eval (Real.exp y) := by
    funext y
    unfold expSum
    rw [Polynomial.eval_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Real.exp_nat_mul]
  have hg1 : ∀ y, HasDerivAt (fun y => P0.eval (Real.exp y))
      (P1.eval (Real.exp y) * Real.exp y) y := by
    intro y
    have h := (P0.hasDerivAt (Real.exp y)).comp y (Real.hasDerivAt_exp y)
    rw [hP0] at h
    exact h
  have hderiv_g : deriv (fun y => P0.eval (Real.exp y)) =
      fun y => P1.eval (Real.exp y) * Real.exp y := funext fun y => (hg1 y).deriv
  have hg2 : ∀ y, HasDerivAt (fun y => P1.eval (Real.exp y) * Real.exp y)
      (Q.eval (Real.exp y) * Real.exp y * Real.exp y + P1.eval (Real.exp y) * Real.exp y) y := by
    intro y
    have h1 := (P1.hasDerivAt (Real.exp y)).comp y (Real.hasDerivAt_exp y)
    rw [hP1] at h1
    exact h1.mul (Real.hasDerivAt_exp y)
  have hiter_g : ∀ y, iteratedDeriv 2 (fun y => P0.eval (Real.exp y)) y =
      Q.eval (Real.exp y) * Real.exp y * Real.exp y + P1.eval (Real.exp y) * Real.exp y := by
    intro y
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_g]
    exact (hg2 y).deriv
  intro y hy
  rw [hexp]
  have hu0 : 0 < Real.exp y := Real.exp_pos y
  have huE : Real.exp y ≤ E := hE ▸ Real.exp_le_exp.2 hy
  have huI : Real.exp y ∈ Icc (0:ℝ) E := ⟨hu0.le, huE⟩
  set u := Real.exp y with hu
  have b0 := hD0 u huI
  have b1 := hD1 u huI
  have b2 : |Q.eval u - G2 u| ≤ ε := hQ_pt u huI
  have hE2 : 0 ≤ ε * E ^ 2 := by positivity
  have hεE : ε * E ^ 2 ≤ η := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hFid0]
    calc |G0 u - P0.eval u| ≤ ε * E * u := b0
      _ ≤ ε * E * E := mul_le_mul_of_nonneg_left huE (by positivity)
      _ = ε * E ^ 2 := by ring
      _ ≤ η := hεE
  · rw [hFid1, hderiv_g]
    simp only
    rw [← hu]
    calc |G1 u * u - P1.eval u * u| = |G1 u - P1.eval u| * u := by
          rw [← sub_mul, abs_mul, abs_of_pos hu0]
      _ ≤ ε * u * u := mul_le_mul_of_nonneg_right b1 hu0.le
      _ ≤ ε * E * E := by
          have : u * u ≤ E * E := mul_le_mul huE huE hu0.le hEpos.le
          nlinarith
      _ = ε * E ^ 2 := by ring
      _ ≤ η := hεE
  · rw [hFid2, hiter_g]
    rw [← hu]
    have hrw : G2 u * u ^ 2 + G1 u * u - (Q.eval u * u * u + P1.eval u * u) =
        (G2 u - Q.eval u) * u ^ 2 + (G1 u - P1.eval u) * u := by ring
    rw [hrw]
    have hA : |(G2 u - Q.eval u) * u ^ 2| ≤ ε * E ^ 2 := by
      rw [abs_mul, abs_sub_comm, abs_of_nonneg (by positivity : (0:ℝ) ≤ u ^ 2)]
      have : u ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ hu0.le huE 2
      calc |Q.eval u - G2 u| * u ^ 2 ≤ ε * u ^ 2 :=
            mul_le_mul_of_nonneg_right b2 (by positivity)
        _ ≤ ε * E ^ 2 := mul_le_mul_of_nonneg_left this hεpos.le
    have hB : |(G1 u - P1.eval u) * u| ≤ ε * E ^ 2 := by
      rw [abs_mul, abs_of_pos hu0]
      calc |G1 u - P1.eval u| * u ≤ ε * u * u := mul_le_mul_of_nonneg_right b1 hu0.le
        _ ≤ ε * E ^ 2 := by
          have : u * u ≤ E * E := mul_le_mul huE huE hu0.le hEpos.le
          nlinarith
    calc |(G2 u - Q.eval u) * u ^ 2 + (G1 u - P1.eval u) * u|
        ≤ |(G2 u - Q.eval u) * u ^ 2| + |(G1 u - P1.eval u) * u| := abs_add_le _ _
      _ ≤ ε * E ^ 2 + ε * E ^ 2 := add_le_add hA hB
      _ ≤ η := by nlinarith

end AD3
end


theorem solution
    (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F) (R : ℝ) (hR : ∀ y ≤ R, F y = 0)
    (M η : ℝ) (hη : 0 < η) :
    ∃ (N : ℕ) (a : Fin (N + 1) → ℝ), ∀ y ≤ M,
      |F y - ∑ k, a k * Real.exp ((k : ℕ) * y)| ≤ η ∧
      |deriv F y - deriv (fun z => ∑ k, a k * Real.exp ((k : ℕ) * z)) y| ≤ η ∧
      |iteratedDeriv 2 F y - iteratedDeriv 2 (fun z => ∑ k, a k * Real.exp ((k : ℕ) * z)) y| ≤ η :=
  AD3.exists_expSum_C2_approx F hF R hR M η hη
