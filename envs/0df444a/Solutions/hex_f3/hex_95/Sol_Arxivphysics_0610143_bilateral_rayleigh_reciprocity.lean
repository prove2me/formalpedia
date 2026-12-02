-- Prove2me | solution 1 for Arxivphysics_0610143.bilateral_rayleigh_reciprocity
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-01T22:33:28.904543+00:00
-- url     : https://prove2.me/submissions/31068e4d-45ba-48a0-b595-485f45ca7a9a

import Mathlib
import Definitions.hex_fb.hex_e9.Def_Arxivphysics_0610143_Basic
import Theorems.hex_d9.hex_a3.Thm_Arxivphysics_0610143_weak_vacuum_flux_balance

open MeasureTheory Matrix Filter Topology
open scoped ENNReal

namespace RayleighWronskianProof

open Arxivphysics_0610143

/-! ### Section 1: Minimal Lebesgue-differentiation vanishing lemma & smooth cutoff integrals -/

noncomputable def bumpSeq (n : ℕ) : ContDiffBump (0 : ℝ × ℝ) where
  rIn := 1 / (2 * ((n : ℝ) + 1))
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_lt_div_iff₀ (by positivity) hn]
    linarith

lemma bumpSeq_rOut_tendsto : Tendsto (fun n => (bumpSeq n).rOut) atTop (nhds 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

lemma isFiniteMeasure_restrict_closedBall (R : ℝ) :
    IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact (ProperSpace.isCompact_closedBall _ _).measure_lt_top⟩

lemma locallyIntegrable_of_memLp_closedBall {v : ℝ × ℝ → ℂ}
    (hv : ∀ R : ℝ, MemLp v 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R))) :
    LocallyIntegrable v volume := by
  intro x
  have := isFiniteMeasure_restrict_closedBall (‖x‖ + 1)
  refine ⟨Metric.closedBall (0 : ℝ × ℝ) (‖x‖ + 1), ?_, ?_⟩
  · exact Metric.closedBall_mem_nhds_of_mem (by simp [Metric.mem_ball, dist_zero_right])
  · exact memLp_one_iff_integrable.mp ((hv (‖x‖ + 1)).mono_exponent (by norm_num))

lemma memLp_indicator_closedBall {v : ℝ × ℝ → ℂ}
    (hv : ∀ R : ℝ, MemLp v 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R))) (R : ℝ) :
    MemLp ((Metric.closedBall (0 : ℝ × ℝ) R).indicator v) 2 volume :=
  (memLp_indicator_iff_restrict measurableSet_closedBall).mpr (hv R)

lemma integrable_mul_bounded_compact {v : ℝ × ℝ → ℂ}
    (hv : ∀ R : ℝ, MemLp v 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)))
    {b : ℝ × ℝ → ℂ} {R : ℝ} (hb_meas : AEStronglyMeasurable b volume)
    (hb_bd : ∃ C : ℝ, ∀ p, ‖b p‖ ≤ C)
    (hb_supp : ∀ p, p ∉ Metric.closedBall (0 : ℝ × ℝ) R → b p = 0) :
    Integrable (fun p => b p * v p) volume := by
  have := isFiniteMeasure_restrict_closedBall R
  rcases hb_bd with ⟨C, hC⟩
  have hw := memLp_indicator_closedBall hv R
  have hm : MemLp (fun p => b p * v p) 2 volume := by
    have h1 : (fun p => b p * v p) =
        fun p => b p * (Metric.closedBall (0 : ℝ × ℝ) R).indicator v p := by
      ext p
      by_cases hp : p ∈ Metric.closedBall (0 : ℝ × ℝ) R
      · rw [Set.indicator_of_mem hp]
      · simp [hb_supp p hp]
    rw [h1]
    refine (hw.norm.const_mul (max C 0)).mono'
      (hb_meas.mul hw.aestronglyMeasurable) (ae_of_all _ fun p => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (le_trans (hC p) (le_max_left _ _)) (norm_nonneg _)
  have h1 : (fun p => b p * v p) =
      (Metric.closedBall (0 : ℝ × ℝ) R).indicator (fun p => b p * v p) := by
    ext p
    by_cases hp : p ∈ Metric.closedBall (0 : ℝ × ℝ) R
    · rw [Set.indicator_of_mem hp]
    · simp [Set.indicator_of_notMem hp, hb_supp p hp]
  rw [h1]
  have hon : IntegrableOn (fun p => b p * v p) (Metric.closedBall (0 : ℝ × ℝ) R) volume :=
    memLp_one_iff_integrable.mp ((hm.restrict (Metric.closedBall (0 : ℝ × ℝ) R)).mono_exponent (by norm_num))
  exact hon.integrable_indicator measurableSet_closedBall

lemma ae_eq_zero_on_compact_of_integral_mul_test_eq_zero {v : ℝ × ℝ → ℂ}
    (hv : ∀ R : ℝ, MemLp v 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)))
    {U K : Set (ℝ × ℝ)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hzero : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ p, v p * (φ p : ℂ) = 0) :
    ∀ᵐ p ∂(volume.restrict K), v p = 0 := by
  have hv_loc : LocallyIntegrable v volume := locallyIntegrable_of_memLp_closedBall hv
  have hae_lim := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := bumpSeq) (K := 2) bumpSeq_rOut_tendsto
    (Eventually.of_forall fun n => by
      change 1 / ((n : ℝ) + 1) ≤ 2 * (1 / (2 * ((n : ℝ) + 1)))
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      field_simp; linarith)
    hv_loc
  obtain ⟨δ, hδ_pos, hδ⟩ : ∃ δ > 0, ∀ p ∈ K, Metric.closedBall p δ ⊆ U := by
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := hK.exists_cthickening_subset_open hU hKU
    exact ⟨δ, hδ_pos, fun p hp q hq =>
      hδ_sub (Metric.mem_cthickening_of_dist_le q p δ K hp (by simpa [Metric.mem_closedBall] using hq))⟩
  rw [ae_restrict_iff' hK.measurableSet]
  filter_upwards [hae_lim] with p hp_lim hpK
  have hconv_zero : ∀ᶠ n in atTop,
      convolution ((bumpSeq n).normed volume) v (ContinuousLinearMap.lsmul ℝ ℝ) volume p = 0 := by
    filter_upwards [bumpSeq_rOut_tendsto.eventually (gt_mem_nhds hδ_pos)] with n hn
    have hswap : convolution ((bumpSeq n).normed volume) v (ContinuousLinearMap.lsmul ℝ ℝ) volume p =
        ∫ y, v y * (((bumpSeq n).normed volume (p - y) : ℝ) : ℂ) := by
      simp only [convolution, ContinuousLinearMap.lsmul_apply, Complex.real_smul]
      have h := MeasureTheory.integral_sub_left_eq_self
        (fun y => ((bumpSeq n).normed volume (p - y) : ℂ) * v y) volume p
      simpa [mul_comm] using h
    rw [hswap]
    let τ : ℝ × ℝ → ℝ := fun y => (bumpSeq n).normed volume (p - y)
    have hτ_cd : ContDiff ℝ (⊤ : ℕ∞) τ :=
      ((bumpSeq n).contDiff_normed (n := ⊤)).comp (contDiff_const.sub contDiff_id)
    have hτ_cs : HasCompactSupport τ :=
      (bumpSeq n).hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft p)
    have hτ_sub : tsupport τ ⊆ U := by
      refine Set.Subset.trans ?_ (hδ p hpK)
      refine closure_minimal ?_ Metric.isClosed_closedBall
      intro y hy
      have hmem : p - y ∈ Metric.ball (0 : ℝ × ℝ) (bumpSeq n).rOut :=
        (bumpSeq n).support_normed_eq (μ := volume) ▸ hy
      simp only [Metric.mem_ball, dist_zero_right] at hmem
      simp only [Metric.mem_closedBall, dist_eq_norm_sub']
      exact (lt_trans hmem hn).le
    exact hzero τ hτ_cd hτ_cs hτ_sub
  have hlim0 : Tendsto (fun n =>
      convolution ((bumpSeq n).normed volume) v (ContinuousLinearMap.lsmul ℝ ℝ) volume p)
      atTop (nhds 0) :=
    tendsto_const_nhds.congr' (hconv_zero.mono fun _ h => h.symm)
  exact tendsto_nhds_unique hp_lim hlim0

/-! ### Cutoff integral identities -/

noncomputable def phi0 (d x : ℝ) : ℝ := Real.smoothTransition (x / d)
noncomputable def chi (d x : ℝ) : ℝ := phi0 d x - phi0 d (x - d)
noncomputable def psiMinus (Z z : ℝ) : ℝ := Real.smoothTransition (z + (Z + 1))
noncomputable def psiPlus (Z z : ℝ) : ℝ := Real.smoothTransition (z - Z)

lemma contDiff_phi0 (d : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (phi0 d) :=
  Real.smoothTransition.contDiff.comp (contDiff_id.div_const d)

lemma contDiff_chi (d : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (chi d) :=
  (contDiff_phi0 d).sub ((contDiff_phi0 d).comp (contDiff_id.sub contDiff_const))

lemma contDiff_psiMinus (Z : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (psiMinus Z) :=
  Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)

lemma contDiff_psiPlus (Z : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (psiPlus Z) :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

lemma phi0_eq_zero {d x : ℝ} (hd : 0 < d) (hx : x ≤ 0) : phi0 d x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx hd.le)

lemma phi0_eq_one {d x : ℝ} (hd : 0 < d) (hx : d ≤ x) : phi0 d x = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div hd).mpr hx)

lemma chi_eq_zero_of_notMem_Icc {d x : ℝ} (hd : 0 < d) (hx : x ∉ Set.Icc 0 (2 * d)) :
    chi d x = 0 := by
  simp only [Set.mem_Icc, not_and_or, not_le] at hx
  rcases hx with hx | hx
  · simp [chi, phi0_eq_zero hd hx.le, phi0_eq_zero hd (by linarith : x - d ≤ 0)]
  · simp [chi, phi0_eq_one hd (by linarith : d ≤ x), phi0_eq_one hd (by linarith : d ≤ x - d)]

lemma deriv_psiMinus_eq_zero_of_notMem_Icc {Z z : ℝ} (hz : z ∉ Set.Icc (-(Z + 1)) (-Z)) :
    deriv (psiMinus Z) z = 0 := by
  simp only [Set.mem_Icc, not_and_or, not_le] at hz
  rcases hz with hz | hz
  · have hev : psiMinus Z =ᶠ[nhds z] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hz) fun y hy =>
        Real.smoothTransition.zero_of_nonpos (by linarith [Set.mem_Iio.mp hy])
    rw [hev.deriv_eq, deriv_const]
  · have hev : psiMinus Z =ᶠ[nhds z] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hz) fun y hy =>
        Real.smoothTransition.one_of_one_le (by linarith [Set.mem_Ioi.mp hy])
    rw [hev.deriv_eq, deriv_const]

lemma deriv_psiPlus_eq_zero_of_notMem_Icc {Z z : ℝ} (hz : z ∉ Set.Icc Z (Z + 1)) :
    deriv (psiPlus Z) z = 0 := by
  simp only [Set.mem_Icc, not_and_or, not_le] at hz
  rcases hz with hz | hz
  · have hev : psiPlus Z =ᶠ[nhds z] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hz) fun y hy =>
        Real.smoothTransition.zero_of_nonpos (by linarith [Set.mem_Iio.mp hy])
    rw [hev.deriv_eq, deriv_const]
  · have hev : psiPlus Z =ᶠ[nhds z] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hz) fun y hy =>
        Real.smoothTransition.one_of_one_le (by linarith [Set.mem_Ioi.mp hy])
    rw [hev.deriv_eq, deriv_const]

lemma integral_deriv_psiPlus (Z : ℝ) : ∫ z : ℝ, deriv (psiPlus Z) z = 1 := by
  have hcont : Continuous (deriv (psiPlus Z)) := (contDiff_psiPlus Z).continuous_deriv (by simp)
  have hsupp : ∀ z ∉ Set.Ioc Z (Z + 1), deriv (psiPlus Z) z = 0 := by
    intro z hz
    by_cases hcc : z ∈ Set.Icc Z (Z + 1)
    · have hzeq : z = Z := by
        simp only [Set.mem_Icc, Set.mem_Ioc, not_and_or, not_lt, not_le] at hcc hz
        rcases hz with hz | hz <;> linarith
      rw [hzeq]
      have hlim : Tendsto (deriv (psiPlus Z)) (nhdsWithin Z (Set.Iio Z)) (nhds (deriv (psiPlus Z) Z)) :=
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h0 : Tendsto (deriv (psiPlus Z)) (nhdsWithin Z (Set.Iio Z)) (nhds 0) :=
        tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy =>
          (deriv_psiPlus_eq_zero_of_notMem_Icc (by simp [Set.mem_Icc]; intro h; linarith [Set.mem_Iio.mp hy])).symm)
      exact tendsto_nhds_unique hlim h0
    · exact deriv_psiPlus_eq_zero_of_notMem_Icc hcc
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    ← intervalIntegral.integral_of_le (by linarith : Z ≤ Z + 1)]
  rw [intervalIntegral.integral_deriv_eq_sub
    (fun x _ => (contDiff_psiPlus Z).differentiable (by simp) x)
    (hcont.intervalIntegrable Z (Z + 1))]
  simp [psiPlus, Real.smoothTransition.one_of_one_le, Real.smoothTransition.zero_of_nonpos]

lemma integral_deriv_psiMinus (Z : ℝ) : ∫ z : ℝ, deriv (psiMinus Z) z = 1 := by
  have hcont : Continuous (deriv (psiMinus Z)) := (contDiff_psiMinus Z).continuous_deriv (by simp)
  have hsupp : ∀ z ∉ Set.Ioc (-(Z + 1)) (-Z), deriv (psiMinus Z) z = 0 := by
    intro z hz
    by_cases hcc : z ∈ Set.Icc (-(Z + 1)) (-Z)
    · have hzeq : z = -(Z + 1) := by
        simp only [Set.mem_Icc, Set.mem_Ioc, not_and_or, not_lt, not_le] at hcc hz
        rcases hz with hz | hz <;> linarith
      rw [hzeq]
      have hlim : Tendsto (deriv (psiMinus Z)) (nhdsWithin (-(Z + 1)) (Set.Iio (-(Z + 1))))
          (nhds (deriv (psiMinus Z) (-(Z + 1)))) :=
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h0 : Tendsto (deriv (psiMinus Z)) (nhdsWithin (-(Z + 1)) (Set.Iio (-(Z + 1)))) (nhds 0) :=
        tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy =>
          (deriv_psiMinus_eq_zero_of_notMem_Icc (by simp [Set.mem_Icc]; intro h; linarith [Set.mem_Iio.mp hy])).symm)
      exact tendsto_nhds_unique hlim h0
    · exact deriv_psiMinus_eq_zero_of_notMem_Icc hcc
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    ← intervalIntegral.integral_of_le (by linarith : -(Z + 1) ≤ -Z)]
  rw [intervalIntegral.integral_deriv_eq_sub
    (fun x _ => (contDiff_psiMinus Z).differentiable (by simp) x)
    (hcont.intervalIntegrable (-(Z + 1)) (-Z))]
  simp [psiMinus, Real.smoothTransition.one_of_one_le, Real.smoothTransition.zero_of_nonpos]

lemma integral_periodic_mul_chi {d : ℝ} (hd : 0 < d) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf_per : ∀ x, f (x + d) = f x) :
    ∫ x : ℝ, f x * (chi d x : ℂ) = ∫ x in (0 : ℝ)..d, f x := by
  have hsupp : ∀ x ∉ Set.Ioc 0 (2 * d), f x * (chi d x : ℂ) = 0 := by
    intro x hx
    by_cases hcc : x ∈ Set.Icc 0 (2 * d)
    · have hx0 : x = 0 := by
        simp only [Set.mem_Icc, Set.mem_Ioc, not_and_or, not_lt, not_le] at hcc hx
        rcases hx with hx | hx <;> linarith
      rw [hx0]
      simp [chi, phi0_eq_zero hd le_rfl, phi0_eq_zero hd (by linarith : -d ≤ 0)]
    · simp [chi_eq_zero_of_notMem_Icc hd hcc]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 2 * d)]
  have hint : Continuous (fun x => f x * (chi d x : ℂ)) :=
    hf_cont.mul (Complex.continuous_ofReal.comp (contDiff_chi d).continuous)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint.intervalIntegrable 0 d) (hint.intervalIntegrable d (2 * d))]
  have h1 : ∫ x in (0 : ℝ)..d, f x * (chi d x : ℂ) =
      ∫ x in (0 : ℝ)..d, f x * (phi0 d x : ℂ) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hd.le] at hx
    simp [chi, phi0_eq_zero hd (by linarith [hx.2] : x - d ≤ 0)]
  have h2 : ∫ x in d..(2 * d), f x * (chi d x : ℂ) =
      ∫ x in (0 : ℝ)..d, f x * (1 - (phi0 d x : ℂ)) := by
    have hcongr : ∫ x in d..(2 * d), f x * (chi d x : ℂ) =
        ∫ x in d..(2 * d), f x * (1 - (phi0 d (x - d) : ℂ)) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith : d ≤ 2 * d)] at hx
      simp [chi, phi0_eq_one hd hx.1]
    rw [hcongr]
    have hshift := intervalIntegral.integral_comp_add_right
      (fun x => f x * (1 - (phi0 d (x - d) : ℂ))) d (a := 0) (b := d)
    have h2d : d + d = 2 * d := by ring
    rw [zero_add, h2d] at hshift
    rw [← hshift]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [hf_per x, add_sub_cancel_right]
  have hint1 : IntervalIntegrable (fun x => f x * (phi0 d x : ℂ)) volume 0 d :=
    (hf_cont.mul (Complex.continuous_ofReal.comp (contDiff_phi0 d).continuous)).intervalIntegrable 0 d
  have hint2 : IntervalIntegrable (fun x => f x * (1 - (phi0 d x : ℂ))) volume 0 d :=
    (hf_cont.mul (continuous_const.sub
      (Complex.continuous_ofReal.comp (contDiff_phi0 d).continuous))).intervalIntegrable 0 d
  rw [h1, h2, ← intervalIntegral.integral_add hint1 hint2]
  congr 1; ext x; ring

/-! ### Section 2: Rayleigh-series exponential decay, classical derivatives, and Wronskian evaluation -/

lemma kzOf_neg (k a : ℝ) : kzOf k (-a) = kzOf k a := by
  simp [kzOf]

lemma kxm_zero (d α : ℝ) : kxm d α 0 = α := by
  simp [kxm]

lemma kxm_neg_neg (d α : ℝ) (m : ℤ) : kxm d (-α) (-m) = -kxm d α m := by
  simp only [kxm, Int.cast_neg]; ring

lemma kzOf_kxm_neg_neg (d k α : ℝ) (m : ℤ) :
    kzOf k (kxm d (-α) (-m)) = kzOf k (kxm d α m) := by
  rw [kxm_neg_neg, kzOf_neg]

lemma kzOf_alpha_ne_zero {k α : ℝ} (hk : 0 < k) (hα : |α| < k) : kzOf k α ≠ 0 := by
  have hsq : α ^ 2 < k ^ 2 := by
    have h1 : |α| ^ 2 < k ^ 2 := sq_lt_sq' (by linarith [abs_nonneg α]) hα
    simpa [sq_abs] using h1
  rw [kzOf, if_pos hsq.le]
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by linarith))

lemma downMode_flip (d k α : ℝ) (m : ℤ) (x z : ℝ) :
    downMode d k α m (x, -z) = upMode d k α m (x, z) := by
  simp only [downMode, upMode, Complex.ofReal_neg]; congr 1; ring

lemma upMode_flip (d k α : ℝ) (m : ℤ) (x z : ℝ) :
    upMode d k α m (x, -z) = downMode d k α m (x, z) := by
  simp only [downMode, upMode, Complex.ofReal_neg]; congr 1; ring

lemma upMode_quasiPeriodic {d : ℝ} (hd : 0 < d) (k α : ℝ) (m : ℤ) (x z : ℝ) :
    upMode d k α m (x + d, z) = Complex.exp (Complex.I * α * d) * upMode d k α m (x, z) := by
  simp only [upMode, kxm]
  rw [← Complex.exp_add]
  have hdiff : Complex.I * ((↑(α + 2 * Real.pi * ↑m / d) : ℂ) * ↑(x + d) +
        kzOf k (α + 2 * Real.pi * ↑m / d) * ↑z) =
      (Complex.I * ↑α * ↑d + Complex.I * ((↑(α + 2 * Real.pi * ↑m / d) : ℂ) * ↑x +
        kzOf k (α + 2 * Real.pi * ↑m / d) * ↑z)) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
    have hd0 : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
    push_cast; field_simp [hd0]; ring
  rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma downMode_quasiPeriodic {d : ℝ} (hd : 0 < d) (k α : ℝ) (m : ℤ) (x z : ℝ) :
    downMode d k α m (x + d, z) = Complex.exp (Complex.I * α * d) * downMode d k α m (x, z) := by
  have h1 := downMode_flip d k α m (x + d) (-z)
  have h2 := downMode_flip d k α m x (-z)
  simp only [neg_neg] at h1 h2
  rw [h1, h2]
  exact upMode_quasiPeriodic hd k α m x (-z)

lemma norm_kzOf_le {k a : ℝ} (hk : 0 < k) : ‖kzOf k a‖ ≤ k + |a| := by
  unfold kzOf
  split_ifs with h
  · rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : Real.sqrt (k ^ 2 - a ^ 2) ≤ Real.sqrt (k ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [sq_nonneg a])
    rw [Real.sqrt_sq hk.le] at h1; linarith [abs_nonneg a]
  · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : Real.sqrt (a ^ 2 - k ^ 2) ≤ Real.sqrt (a ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [sq_nonneg k])
    rw [Real.sqrt_sq_eq_abs] at h1; linarith

lemma upMode_factor (d k α : ℝ) (m : ℤ) (x z z₀ : ℝ) :
    upMode d k α m (x, z) =
      Complex.exp (Complex.I * (kxm d α m : ℂ) * (x : ℂ)) *
      Complex.exp (Complex.I * kzOf k (kxm d α m) * ((z - z₀ : ℝ) : ℂ)) *
      upMode d k α m (0, z₀) := by
  simp only [upMode]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring

lemma norm_exp_I_ofReal (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

lemma norm_exp_I_kzOf_le_one {k a Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ‖Complex.exp (Complex.I * kzOf k a * (Δ : ℂ))‖ ≤ 1 := by
  unfold kzOf
  split_ifs with h
  · have : Complex.I * (Real.sqrt (k ^ 2 - a ^ 2) : ℂ) * (Δ : ℂ) =
        Complex.I * ((Real.sqrt (k ^ 2 - a ^ 2) * Δ : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_exp_I_ofReal]
  · have : Complex.I * (Complex.I * (Real.sqrt (a ^ 2 - k ^ 2) : ℂ)) * (Δ : ℂ) =
        ((-(Real.sqrt (a ^ 2 - k ^ 2) * Δ) : ℝ) : ℂ) := by
      push_cast; rw [← mul_assoc, Complex.I_mul_I]; ring
    rw [this, Complex.norm_exp_ofReal]
    exact Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg (a ^ 2 - k ^ 2)])

lemma norm_exp_I_kzOf_le_exp {k a Δ r : ℝ} (hk : 0 < k) (hΔ : 0 ≤ Δ)
    (hr0 : 0 ≤ r) (hr : r ≤ |a| - k) :
    ‖Complex.exp (Complex.I * kzOf k a * (Δ : ℂ))‖ ≤ Real.exp (-r * Δ) := by
  have ha : k ≤ |a| := by linarith
  by_cases hgt : a ^ 2 ≤ k ^ 2
  · have haeq : |a| = k := by
      have : |a| ^ 2 ≤ k ^ 2 := by simpa [sq_abs] using hgt
      nlinarith [abs_nonneg a]
    have hr0' : r = 0 := by linarith
    rw [hr0', neg_zero, zero_mul, Real.exp_zero]
    exact norm_exp_I_kzOf_le_one hΔ
  · unfold kzOf
    rw [if_neg hgt]
    have : Complex.I * (Complex.I * (Real.sqrt (a ^ 2 - k ^ 2) : ℂ)) * (Δ : ℂ) =
        ((-(Real.sqrt (a ^ 2 - k ^ 2) * Δ) : ℝ) : ℂ) := by
      push_cast; rw [← mul_assoc, Complex.I_mul_I]; ring
    rw [this, Complex.norm_exp_ofReal]
    apply Real.exp_le_exp.mpr
    have hsq : r ^ 2 ≤ a ^ 2 - k ^ 2 := by
      have habs : a ^ 2 = |a| ^ 2 := (sq_abs a).symm
      rw [habs]; nlinarith
    have hrt : r ≤ Real.sqrt (a ^ 2 - k ^ 2) := by
      rw [← Real.sqrt_sq hr0]; exact Real.sqrt_le_sqrt hsq
    nlinarith

lemma summable_exp_nat_abs {γ : ℝ} (hγ : 0 < γ) :
    Summable (fun m : ℤ => Real.exp (-γ * |(m : ℝ)|)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hnat : Summable (fun n : ℕ => Real.exp (-γ * (n : ℝ))) := by
    have heq : (fun n : ℕ => Real.exp (-γ * (n : ℝ))) = fun n : ℕ => (Real.exp (-γ)) ^ n := by
      ext n; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [heq]
    exact summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  refine ⟨?_, ?_⟩
  · simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hnat
  · simpa [Int.cast_neg, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hnat

lemma rayleigh_upper_bound {d k α z₀ : ℝ} (hd : 0 < d) (hk : 0 < k) {a : ℤ → ℂ}
    (hs0 : Summable (fun m : ℤ => a m * upMode d k α m (0, z₀))) :
    ∃ M : ℤ → ℝ, Summable M ∧ (∀ m, 0 ≤ M m) ∧
      ∀ (m : ℤ) (x z : ℝ), z₀ + 1 / 2 ≤ z →
        ‖a m * upMode d k α m (x, z)‖ ≤ M m ∧
        ‖Complex.I * kzOf k (kxm d α m) * (a m * upMode d k α m (x, z))‖ ≤ M m := by
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℤ, ‖a m * upMode d k α m (0, z₀)‖ ≤ B := by
    have ht : Tendsto (fun m : ℤ => ‖a m * upMode d k α m (0, z₀)‖) cofinite (nhds 0) := by
      simpa using hs0.tendsto_cofinite_zero.norm
    have hev : ∀ᶠ m : ℤ in cofinite, ‖a m * upMode d k α m (0, z₀)‖ < 1 :=
      ht.eventually (gt_mem_nhds one_pos)
    rw [Filter.eventually_cofinite] at hev
    set S : Finset ℤ := hev.toFinset
    refine ⟨1 + ∑ m ∈ S, ‖a m * upMode d k α m (0, z₀)‖, by positivity, fun m => ?_⟩
    by_cases hm : m ∈ S
    · have hle : ‖a m * upMode d k α m (0, z₀)‖ ≤ ∑ n ∈ S, ‖a n * upMode d k α n (0, z₀)‖ :=
        Finset.single_le_sum (f := fun n => ‖a n * upMode d k α n (0, z₀)‖)
          (fun _ _ => norm_nonneg _) hm
      linarith
    · have hlt : ‖a m * upMode d k α m (0, z₀)‖ < 1 := by
        by_contra hge; exact hm (hev.mem_toFinset.mpr hge)
      have hsum0 : 0 ≤ ∑ n ∈ S, ‖a n * upMode d k α n (0, z₀)‖ :=
        Finset.sum_nonneg fun _ _ => norm_nonneg _
      linarith
  set γ : ℝ := Real.pi / (2 * d)
  have hγ : 0 < γ := by positivity
  set E₀ : ℝ := Real.exp ((|α| + k) / 2)
  have hE₀ : 1 ≤ E₀ := Real.one_le_exp (by positivity)
  set C_tot : ℝ := B * E₀ * (1 + k + |α| + (2 * Real.pi / d) * (2 / γ))
  have hC_tot : 0 ≤ C_tot := by positivity
  refine ⟨fun m => C_tot * Real.exp (-(γ / 2) * |(m : ℝ)|),
    (summable_exp_nat_abs (by positivity : 0 < γ / 2)).mul_left C_tot,
    fun m => by positivity, fun m x z hz => ?_⟩
  have hΔ : 1 / 2 ≤ z - z₀ := by linarith
  have hΔ0 : 0 ≤ z - z₀ := by linarith
  have hexp_bd : ‖Complex.exp (Complex.I * kzOf k (kxm d α m) * ((z - z₀ : ℝ) : ℂ))‖ ≤
      E₀ * Real.exp (-γ * |(m : ℝ)|) := by
    by_cases hbig : |α| + k ≤ (Real.pi / d) * |(m : ℝ)|
    · have hkx : (Real.pi / d) * |(m : ℝ)| ≤ |kxm d α m| - k := by
        have htri : |2 * Real.pi * (m : ℝ) / d| - |α| ≤ |α + 2 * Real.pi * (m : ℝ) / d| := by
          have := abs_sub_abs_le_abs_sub (2 * Real.pi * (m : ℝ) / d) (-α)
          simpa [sub_neg_eq_add, add_comm] using this
        have habs_eq : |2 * Real.pi * (m : ℝ) / d| = 2 * ((Real.pi / d) * |(m : ℝ)|) := by
          rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos Real.pi_pos, abs_of_pos hd]; ring
        change (Real.pi / d) * |(m : ℝ)| ≤ |α + 2 * Real.pi * (m : ℝ) / d| - k
        linarith
      have h1 := norm_exp_I_kzOf_le_exp hk hΔ0 (by positivity : 0 ≤ (Real.pi / d) * |(m : ℝ)|) hkx
      have h2 : -((Real.pi / d) * |(m : ℝ)|) * (z - z₀) ≤ -γ * |(m : ℝ)| := by
        have : γ = (Real.pi / d) * (1 / 2) := by simp [γ]; ring
        rw [this]
        nlinarith [mul_nonneg (div_nonneg Real.pi_pos.le hd.le) (abs_nonneg (m : ℝ))]
      calc ‖Complex.exp (Complex.I * kzOf k (kxm d α m) * ((z - z₀ : ℝ) : ℂ))‖
          ≤ Real.exp (-((Real.pi / d) * |(m : ℝ)|) * (z - z₀)) := h1
        _ ≤ Real.exp (-γ * |(m : ℝ)|) := Real.exp_le_exp.mpr h2
        _ ≤ E₀ * Real.exp (-γ * |(m : ℝ)|) := by nlinarith [Real.exp_pos (-γ * |(m : ℝ)|)]
    · have hlt : (Real.pi / d) * |(m : ℝ)| < |α| + k := lt_of_not_ge hbig
      have h1 : ‖Complex.exp (Complex.I * kzOf k (kxm d α m) * ((z - z₀ : ℝ) : ℂ))‖ ≤ 1 :=
        norm_exp_I_kzOf_le_one hΔ0
      have h2 : (1 : ℝ) ≤ E₀ * Real.exp (-γ * |(m : ℝ)|) := by
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        have : γ * |(m : ℝ)| = ((Real.pi / d) * |(m : ℝ)|) / 2 := by simp [γ]; ring
        linarith
      exact le_trans h1 h2
  have hbase : ‖a m * upMode d k α m (x, z)‖ ≤ B * E₀ * Real.exp (-γ * |(m : ℝ)|) := by
    rw [upMode_factor d k α m x z z₀]
    have hre : a m * (Complex.exp (Complex.I * (kxm d α m : ℂ) * (x : ℂ)) *
        Complex.exp (Complex.I * kzOf k (kxm d α m) * ((z - z₀ : ℝ) : ℂ)) *
        upMode d k α m (0, z₀)) =
      Complex.exp (Complex.I * ((kxm d α m * x : ℝ) : ℂ)) *
      Complex.exp (Complex.I * kzOf k (kxm d α m) * ((z - z₀ : ℝ) : ℂ)) *
      (a m * upMode d k α m (0, z₀)) := by push_cast; ring
    rw [hre, norm_mul, norm_mul, norm_exp_I_ofReal, one_mul]
    calc ‖Complex.exp (Complex.I * kzOf k (kxm d α m) * ((z - z₀ : ℝ) : ℂ))‖ *
            ‖a m * upMode d k α m (0, z₀)‖
        ≤ (E₀ * Real.exp (-γ * |(m : ℝ)|)) * B :=
          mul_le_mul hexp_bd (hB m) (norm_nonneg _) (by positivity)
      _ = B * E₀ * Real.exp (-γ * |(m : ℝ)|) := by ring
  have hlin_exp : |(m : ℝ)| * Real.exp (-γ * |(m : ℝ)|) ≤ (2 / γ) * Real.exp (-(γ / 2) * |(m : ℝ)|) := by
    have hle : (γ / 2) * |(m : ℝ)| ≤ Real.exp ((γ / 2) * |(m : ℝ)|) := by
      linarith [Real.add_one_le_exp ((γ / 2) * |(m : ℝ)|)]
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-γ * |(m : ℝ)|)).le
    rw [← Real.exp_add] at hmul
    have hexp_eq : (γ / 2) * |(m : ℝ)| + -γ * |(m : ℝ)| = -(γ / 2) * |(m : ℝ)| := by ring
    rw [hexp_eq] at hmul
    have hpos : 0 < γ / 2 := by positivity
    have hdiv : |(m : ℝ)| * Real.exp (-γ * |(m : ℝ)|) ≤ Real.exp (-(γ / 2) * |(m : ℝ)|) / (γ / 2) :=
      (le_div_iff₀' hpos).mpr (by linarith [show (γ / 2) * (|(m : ℝ)| * Real.exp (-γ * |(m : ℝ)|)) =
        (γ / 2) * |(m : ℝ)| * Real.exp (-γ * |(m : ℝ)|) by ring])
    have hrew : Real.exp (-(γ / 2) * |(m : ℝ)|) / (γ / 2) = (2 / γ) * Real.exp (-(γ / 2) * |(m : ℝ)|) := by
      field_simp
    rwa [hrew] at hdiv
  have hexp_mono : Real.exp (-γ * |(m : ℝ)|) ≤ Real.exp (-(γ / 2) * |(m : ℝ)|) :=
    Real.exp_le_exp.mpr (by nlinarith [abs_nonneg (m : ℝ)])
  constructor
  · calc ‖a m * upMode d k α m (x, z)‖
        ≤ B * E₀ * Real.exp (-γ * |(m : ℝ)|) := hbase
      _ ≤ B * E₀ * Real.exp (-(γ / 2) * |(m : ℝ)|) := mul_le_mul_of_nonneg_left hexp_mono (by positivity)
      _ ≤ C_tot * Real.exp (-(γ / 2) * |(m : ℝ)|) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have h1 : (1 : ℝ) ≤ 1 + k + |α| + (2 * Real.pi / d) * (2 / γ) := by
            linarith [show 0 ≤ k + |α| + (2 * Real.pi / d) * (2 / γ) by positivity]
          calc B * E₀ = B * E₀ * 1 := (mul_one _).symm
            _ ≤ B * E₀ * (1 + k + |α| + (2 * Real.pi / d) * (2 / γ)) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
  · rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
    have hkz : ‖kzOf k (kxm d α m)‖ ≤ k + |α| + (2 * Real.pi / d) * |(m : ℝ)| := by
      have h1 := norm_kzOf_le (a := kxm d α m) hk
      have h2 : |kxm d α m| ≤ |α| + (2 * Real.pi / d) * |(m : ℝ)| := by
        calc |α + 2 * Real.pi * (m : ℝ) / d|
            ≤ |α| + |2 * Real.pi * (m : ℝ) / d| := abs_add_le _ _
          _ = |α| + (2 * Real.pi / d) * |(m : ℝ)| := by
              rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                abs_of_pos Real.pi_pos, abs_of_pos hd]; ring
      linarith
    calc ‖kzOf k (kxm d α m)‖ * ‖a m * upMode d k α m (x, z)‖
        ≤ (k + |α| + (2 * Real.pi / d) * |(m : ℝ)|) * (B * E₀ * Real.exp (-γ * |(m : ℝ)|)) :=
          mul_le_mul hkz hbase (norm_nonneg _) (by positivity)
      _ = B * E₀ * ((k + |α|) * Real.exp (-γ * |(m : ℝ)|) +
            (2 * Real.pi / d) * (|(m : ℝ)| * Real.exp (-γ * |(m : ℝ)|))) := by ring
      _ ≤ B * E₀ * ((k + |α|) * Real.exp (-(γ / 2) * |(m : ℝ)|) +
            (2 * Real.pi / d) * ((2 / γ) * Real.exp (-(γ / 2) * |(m : ℝ)|))) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
          · exact mul_le_mul_of_nonneg_left hexp_mono (by positivity)
          · exact mul_le_mul_of_nonneg_left hlin_exp (by positivity)
      _ = B * E₀ * (k + |α| + (2 * Real.pi / d) * (2 / γ)) * Real.exp (-(γ / 2) * |(m : ℝ)|) := by ring
      _ ≤ C_tot * Real.exp (-(γ / 2) * |(m : ℝ)|) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have h1 : k + |α| + (2 * Real.pi / d) * (2 / γ) ≤
              1 + k + |α| + (2 * Real.pi / d) * (2 / γ) := by linarith
          exact mul_le_mul_of_nonneg_left h1 (by positivity)

noncomputable def dzUpper (d k α : ℝ) (c : ℂ) (a : ℤ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (-Complex.I * kzOf k α) * (c * downMode d k α 0 p) +
  ∑' m : ℤ, (Complex.I * kzOf k (kxm d α m)) * (a m * upMode d k α m p)

lemma hasDerivAt_upMode_z (d k α : ℝ) (m : ℤ) (x z : ℝ) :
    HasDerivAt (fun z' : ℝ => upMode d k α m (x, z'))
      (Complex.I * kzOf k (kxm d α m) * upMode d k α m (x, z)) z := by
  have h1 : HasDerivAt (fun z' : ℝ => Complex.I * ((kxm d α m : ℂ) * (x : ℂ) +
      kzOf k (kxm d α m) * (z' : ℂ))) (Complex.I * kzOf k (kxm d α m)) z := by
    have hz : HasDerivAt (fun z' : ℝ => (z' : ℂ)) 1 z := Complex.ofRealCLM.hasDerivAt
    have hmul := hz.const_mul (kzOf k (kxm d α m))
    have hadd := hmul.const_add ((kxm d α m : ℂ) * (x : ℂ))
    simpa using hadd.const_mul Complex.I
  simpa [upMode, mul_comm] using h1.cexp

lemma hasDerivAt_downMode_z (d k α : ℝ) (m : ℤ) (x z : ℝ) :
    HasDerivAt (fun z' : ℝ => downMode d k α m (x, z'))
      (-Complex.I * kzOf k (kxm d α m) * downMode d k α m (x, z)) z := by
  have h1 : HasDerivAt (fun z' : ℝ => Complex.I * ((kxm d α m : ℂ) * (x : ℂ) -
      kzOf k (kxm d α m) * (z' : ℂ))) (-Complex.I * kzOf k (kxm d α m)) z := by
    have hz : HasDerivAt (fun z' : ℝ => (z' : ℂ)) 1 z := Complex.ofRealCLM.hasDerivAt
    have hmul := hz.const_mul (kzOf k (kxm d α m))
    have hsub := (hasDerivAt_const z ((kxm d α m : ℂ) * (x : ℂ))).sub hmul
    simpa [mul_neg, neg_mul] using hsub.const_mul Complex.I
  simpa [downMode, mul_comm] using h1.cexp

lemma continuous_upMode (d k α : ℝ) (m : ℤ) : Continuous (upMode d k α m) := by
  unfold upMode
  refine Complex.continuous_exp.comp (continuous_const.mul ?_)
  exact (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).add
    (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))

lemma continuous_downMode (d k α : ℝ) (m : ℤ) : Continuous (downMode d k α m) := by
  unfold downMode
  refine Complex.continuous_exp.comp (continuous_const.mul ?_)
  exact (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).sub
    (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))

lemma rayleigh_upper_regularity {d k h α : ℝ} (hd : 0 < d) (hk : 0 < k)
    {u : ℝ × ℝ → ℂ} {c : ℂ} {a : ℤ → ℂ}
    (hup : ∀ x z : ℝ, h < z →
      HasSum (fun m : ℤ => a m * upMode d k α m (x, z))
        (u (x, z) - c * downMode d k α 0 (x, z))) :
    let h₀ : ℝ := |h| + 1
    ContinuousOn u {p : ℝ × ℝ | h₀ + 1 / 2 < p.2} ∧
    ContinuousOn (dzUpper d k α c a) {p : ℝ × ℝ | h₀ + 1 / 2 < p.2} ∧
    (∀ x z : ℝ, h₀ + 1 / 2 < z →
      HasDerivAt (fun z' => u (x, z')) (dzUpper d k α c a (x, z)) z) ∧
    (∀ x z : ℝ, h₀ + 1 / 2 < z →
      dzUpper d k α c a (x + d, z) = Complex.exp (Complex.I * α * d) * dzUpper d k α c a (x, z)) := by
  intro h₀
  have hh₀ : h < h₀ := by linarith [le_abs_self h]
  have hs0 : Summable (fun m : ℤ => a m * upMode d k α m (0, h₀)) := (hup 0 h₀ hh₀).summable
  obtain ⟨M, hM_sum, _, hM⟩ := rayleigh_upper_bound hd hk hs0
  have hu_eq : ∀ p : ℝ × ℝ, h₀ + 1 / 2 < p.2 →
      u p = c * downMode d k α 0 p + ∑' m : ℤ, a m * upMode d k α m p := by
    intro ⟨x, z⟩ hz
    have hgt : h < z := by linarith
    have hs := (hup x z hgt).tsum_eq
    linear_combination -hs
  have hcont_sum : ContinuousOn (fun p : ℝ × ℝ => ∑' m : ℤ, a m * upMode d k α m p)
      {p : ℝ × ℝ | h₀ + 1 / 2 < p.2} :=
    continuousOn_tsum (fun m => (continuous_const.mul (continuous_upMode d k α m)).continuousOn)
      hM_sum (fun m p hp => (hM m p.1 p.2 (le_of_lt hp)).1)
  have hcont_u : ContinuousOn u {p : ℝ × ℝ | h₀ + 1 / 2 < p.2} := by
    have hc1 : ContinuousOn (fun p : ℝ × ℝ => c * downMode d k α 0 p) {p : ℝ × ℝ | h₀ + 1 / 2 < p.2} :=
      (continuous_const.mul (continuous_downMode d k α 0)).continuousOn
    exact (hc1.add hcont_sum).congr fun p hp => hu_eq p hp
  have hcont_dz : ContinuousOn (dzUpper d k α c a) {p : ℝ × ℝ | h₀ + 1 / 2 < p.2} := by
    unfold dzUpper
    have hc1 : ContinuousOn (fun p : ℝ × ℝ => (-Complex.I * kzOf k α) * (c * downMode d k α 0 p))
        {p : ℝ × ℝ | h₀ + 1 / 2 < p.2} :=
      (continuous_const.mul (continuous_const.mul (continuous_downMode d k α 0))).continuousOn
    refine hc1.add ?_
    exact continuousOn_tsum
      (fun m => (continuous_const.mul (continuous_const.mul (continuous_upMode d k α m))).continuousOn)
      hM_sum (fun m p hp => (hM m p.1 p.2 (le_of_lt hp)).2)
  have hderiv : ∀ x z : ℝ, h₀ + 1 / 2 < z →
      HasDerivAt (fun z' => u (x, z')) (dzUpper d k α c a (x, z)) z := by
    intro x z hz
    have hts : HasDerivAt (fun z' : ℝ => ∑' m : ℤ, a m * upMode d k α m (x, z'))
        (∑' m : ℤ, (Complex.I * kzOf k (kxm d α m)) * (a m * upMode d k α m (x, z))) z := by
      refine hasDerivAt_tsum_of_isPreconnected hM_sum isOpen_Ioi isPreconnected_Ioi
        (fun m y _ => ?_) (fun m y hy => (hM m x y (le_of_lt hy)).2) hz ?_ hz
      · have h1 := (hasDerivAt_upMode_z d k α m x y).const_mul (a m)
        have heq : a m * (Complex.I * kzOf k (kxm d α m) * upMode d k α m (x, y)) =
            Complex.I * kzOf k (kxm d α m) * (a m * upMode d k α m (x, y)) := by ring
        rwa [heq] at h1
      · exact (hup x z (by linarith)).summable
    have hd0 : HasDerivAt (fun z' : ℝ => c * downMode d k α 0 (x, z'))
        ((-Complex.I * kzOf k α) * (c * downMode d k α 0 (x, z))) z := by
      have h1 := (hasDerivAt_downMode_z d k α 0 x z).const_mul c
      rw [kxm_zero] at h1
      have heq : c * (-Complex.I * kzOf k α * downMode d k α 0 (x, z)) =
          (-Complex.I * kzOf k α) * (c * downMode d k α 0 (x, z)) := by ring
      rwa [heq] at h1
    have hsum := hd0.add hts
    refine hsum.congr_of_eventuallyEq ?_
    exact Filter.eventually_of_mem (Ioi_mem_nhds hz) fun z' hz' => hu_eq (x, z') hz'
  have hqp : ∀ x z : ℝ, h₀ + 1 / 2 < z →
      dzUpper d k α c a (x + d, z) = Complex.exp (Complex.I * α * d) * dzUpper d k α c a (x, z) := by
    intro x z hz
    simp only [dzUpper]
    rw [downMode_quasiPeriodic hd k α 0 x z]
    have hts_eq : ∑' m : ℤ, Complex.I * kzOf k (kxm d α m) * (a m * upMode d k α m (x + d, z)) =
        Complex.exp (Complex.I * α * d) *
        ∑' m : ℤ, Complex.I * kzOf k (kxm d α m) * (a m * upMode d k α m (x, z)) := by
      rw [← tsum_mul_left]
      congr 1; ext m
      rw [upMode_quasiPeriodic hd k α m x z]; ring
    rw [hts_eq]; ring
  exact ⟨hcont_u, hcont_dz, hderiv, hqp⟩

lemma weakGrad_eq_dzUpper_ae {d k h α : ℝ} (hd : 0 < d) (hk : 0 < k)
    {u : ℝ × ℝ → ℂ} {g : ℝ × ℝ → Fin 2 → ℂ} {c : ℂ} {a : ℤ → ℂ}
    (hg : ∀ i R, MemLp (fun p => g p i) 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)))
    (hwg : ∀ (i : Fin 2) (φ : ℝ × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ p, u p * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ) = -∫ p, g p i * ((φ p : ℝ) : ℂ))
    (hup : ∀ x z : ℝ, h < z →
      HasSum (fun m : ℤ => a m * upMode d k α m (x, z))
        (u (x, z) - c * downMode d k α 0 (x, z)))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKU : K ⊆ {p : ℝ × ℝ | |h| + 1 + 1 / 2 < p.2}) :
    ∀ᵐ p ∂(volume.restrict K), g p 1 = dzUpper d k α c a p := by
  set U : Set (ℝ × ℝ) := {p : ℝ × ℝ | |h| + 1 + 1 / 2 < p.2}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_snd
  obtain ⟨hcont_u, hcont_dz, hderiv, _⟩ := rayleigh_upper_regularity hd hk hup
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hK.exists_cthickening_subset_open hU_open hKU
  set V : Set (ℝ × ℝ) := Metric.thickening (δ / 2) K
  have hV_open : IsOpen V := Metric.isOpen_thickening
  have hKV : K ⊆ V := Metric.self_subset_thickening (by positivity) K
  have hclV_sub : closure V ⊆ U :=
    Set.Subset.trans (Metric.closure_thickening_subset_cthickening (δ / 2) K)
      (Set.Subset.trans (Metric.cthickening_mono (by linarith) K) hδ_sub)
  have hclV_compact : IsCompact (closure V) := by
    obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : ℝ × ℝ)
    have hV_sub : V ⊆ Metric.closedBall (0 : ℝ × ℝ) (max R 0 + δ) := by
      intro p hp
      rw [Metric.mem_thickening_iff] at hp
      rcases hp with ⟨q, hqK, hpq⟩
      have hqR : ‖q‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hKR hqK
      simp only [Metric.mem_closedBall, dist_zero_right]
      calc ‖p‖ = dist p 0 := (dist_zero_right p).symm
        _ ≤ dist p q + dist q 0 := dist_triangle p q 0
        _ ≤ δ / 2 + R := add_le_add hpq.le (by simpa [dist_zero_right] using hqR)
        _ ≤ max R 0 + δ := by linarith [le_max_left R 0]
    exact (ProperSpace.isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
      (closure_minimal hV_sub Metric.isClosed_closedBall)
  have hdz_mem : ∀ R : ℝ, MemLp ((closure V).indicator (dzUpper d k α c a)) 2
      (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)) := by
    intro R
    have := isFiniteMeasure_restrict_closedBall R
    obtain ⟨M, hM⟩ := hclV_compact.exists_bound_of_continuousOn (hcont_dz.mono hclV_sub)
    have hmeas : AEStronglyMeasurable ((closure V).indicator (dzUpper d k α c a))
        (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)) :=
      ((aestronglyMeasurable_indicator_iff isClosed_closure.measurableSet).mpr
        ((hcont_dz.mono hclV_sub).aestronglyMeasurable isClosed_closure.measurableSet)).restrict
    refine MemLp.of_bound hmeas (max M 0) (ae_of_all _ fun p => ?_)
    by_cases hp : p ∈ closure V
    · rw [Set.indicator_of_mem hp]; exact le_trans (hM p hp) (le_max_left _ _)
    · rw [Set.indicator_of_notMem hp, norm_zero]; exact le_max_right _ _
  let v : ℝ × ℝ → ℂ := fun p => g p 1 - (closure V).indicator (dzUpper d k α c a) p
  have hv_mem : ∀ R : ℝ, MemLp v 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)) :=
    fun R => (hg 1 R).sub (hdz_mem R)
  have hzero : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ V →
      ∫ p, v p * (φ p : ℂ) = 0 := by
    intro φ hφ_cd hφ_cs hφ_sub
    have hφU : tsupport φ ⊆ U := Set.Subset.trans hφ_sub (Set.Subset.trans subset_closure hclV_sub)
    have hφclV : tsupport φ ⊆ closure V := Set.Subset.trans hφ_sub subset_closure
    have h1 : ∫ p, u p * ((fderiv ℝ φ p (coordDir 1) : ℝ) : ℂ) =
        -∫ p, (closure V).indicator (dzUpper d k α c a) p * (φ p : ℂ) := by
      have hcont_lhs : Continuous (fun p : ℝ × ℝ => u p * ((fderiv ℝ φ p (coordDir 1) : ℝ) : ℂ)) := by
        rw [continuous_iff_continuousAt]
        intro p
        by_cases hp : p ∈ U
        · exact (hcont_u.continuousAt (hU_open.mem_nhds hp)).mul
            (Complex.continuous_ofReal.comp ((hφ_cd.continuous_fderiv (by simp)).clm_apply continuous_const)).continuousAt
        · have hnot : p ∉ tsupport φ := fun hmem => hp (hφU hmem)
          have hopen : (tsupport φ)ᶜ ∈ nhds p := (isClosed_tsupport φ).isOpen_compl.mem_nhds hnot
          have hev : (fun q => u q * ((fderiv ℝ φ q (coordDir 1) : ℝ) : ℂ)) =ᶠ[nhds p] 0 := by
            filter_upwards [hopen] with q hq
            have h0 : fderiv ℝ φ q = 0 := image_eq_zero_of_notMem_tsupport
              (fun h => hq (tsupport_fderiv_subset ℝ h))
            simp [h0]
          exact continuousAt_const.congr hev.symm
      have hcs_lhs : HasCompactSupport (fun p : ℝ × ℝ => u p * ((fderiv ℝ φ p (coordDir 1) : ℝ) : ℂ)) :=
        HasCompactSupport.of_support_subset_isCompact hφ_cs.isCompact fun p hp => by
          by_contra hnot
          have h0 : fderiv ℝ φ p = 0 := image_eq_zero_of_notMem_tsupport
            (fun h => hnot (tsupport_fderiv_subset ℝ h))
          exact hp (by simp [h0])
      have hcont_rhs : Continuous (fun p : ℝ × ℝ => (closure V).indicator (dzUpper d k α c a) p * (φ p : ℂ)) := by
        have heq : (fun p : ℝ × ℝ => (closure V).indicator (dzUpper d k α c a) p * (φ p : ℂ)) =
            fun p => dzUpper d k α c a p * (φ p : ℂ) := by
          ext p
          by_cases hp : p ∈ closure V
          · rw [Set.indicator_of_mem hp]
          · have h0 : φ p = 0 := image_eq_zero_of_notMem_tsupport (fun h => hp (hφclV h))
            simp [h0]
        rw [heq, continuous_iff_continuousAt]
        intro p
        by_cases hp : p ∈ U
        · exact (hcont_dz.continuousAt (hU_open.mem_nhds hp)).mul
            (Complex.continuous_ofReal.comp hφ_cd.continuous).continuousAt
        · have hnot : p ∉ tsupport φ := fun hmem => hp (hφU hmem)
          have hopen : (tsupport φ)ᶜ ∈ nhds p := (isClosed_tsupport φ).isOpen_compl.mem_nhds hnot
          have hev : (fun q => dzUpper d k α c a q * (φ q : ℂ)) =ᶠ[nhds p] 0 := by
            filter_upwards [hopen] with q hq
            have h0 : φ q = 0 := image_eq_zero_of_notMem_tsupport hq
            simp [h0]
          exact continuousAt_const.congr hev.symm
      have hcs_rhs : HasCompactSupport (fun p : ℝ × ℝ => (closure V).indicator (dzUpper d k α c a) p * (φ p : ℂ)) :=
        HasCompactSupport.of_support_subset_isCompact hφ_cs.isCompact fun p hp => by
          by_contra hnot
          have h0 : φ p = 0 := image_eq_zero_of_notMem_tsupport hnot
          exact hp (by simp [h0])
      rw [Measure.volume_eq_prod,
        MeasureTheory.integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hcont_lhs.integrable_of_hasCompactSupport hcs_lhs),
        MeasureTheory.integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hcont_rhs.integrable_of_hasCompactSupport hcs_rhs),
        ← integral_neg]
      congr 1; ext x
      have hdz_φ : ∀ z : ℝ, HasDerivAt (fun z' => ((φ (x, z') : ℝ) : ℂ))
          ((fderiv ℝ φ (x, z) (coordDir 1) : ℝ) : ℂ) z := by
        intro z
        have h1 : HasFDerivAt φ (fderiv ℝ φ (x, z)) (x, z) :=
          (hφ_cd.differentiable (by simp) _).hasFDerivAt
        have h2 : HasDerivAt (fun z' : ℝ => (x, z')) (coordDir 1) z := by
          simpa [coordDir] using (hasDerivAt_const z x).prodMk (hasDerivAt_id z)
        exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z (h1.comp_hasDerivAt z h2)
      have hsupp_slice : tsupport (fun z' : ℝ => ((φ (x, z') : ℝ) : ℂ)) ⊆ Set.Ioi (|h| + 1 + 1 / 2) := by
        intro z' hz'
        have hmem : (x, z') ∈ tsupport φ := by
          have hsub : Function.support (fun y : ℝ => ((φ (x, y) : ℝ) : ℂ)) ⊆ (fun y : ℝ => (x, y)) ⁻¹' tsupport φ := by
            intro y hy
            simp only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero] at hy
            exact subset_tsupport φ hy
          have hcl : IsClosed ((fun y : ℝ => (x, y)) ⁻¹' tsupport φ) :=
            (isClosed_tsupport φ).preimage (continuous_const.prodMk continuous_id)
          exact closure_minimal hsub hcl hz'
        exact hφU hmem
      obtain ⟨Rφ, hRφ⟩ := hφ_cs.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
      have hnot_ball : ∀ z' : ℝ, z' ∉ Set.Icc (-Rφ) Rφ → (x, z') ∉ tsupport φ := by
        intro z' hz' hmem
        have hb := hRφ hmem
        simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs] at hb
        exact hz' (abs_le.mp hb.2)
      have hint_uv' : Integrable (fun z' : ℝ => u (x, z') * ((fderiv ℝ φ (x, z') (coordDir 1) : ℝ) : ℂ)) volume := by
        refine (hcont_lhs.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport ?_
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -Rφ) (b := Rφ)) fun z' hz' => ?_
        by_contra hnot
        have h0 : fderiv ℝ φ (x, z') = 0 := image_eq_zero_of_notMem_tsupport
          (fun h => hnot_ball z' hnot (tsupport_fderiv_subset ℝ h))
        exact hz' (by simp [h0])
      have hint_u'v : Integrable (fun z' : ℝ => dzUpper d k α c a (x, z') * ((φ (x, z') : ℝ) : ℂ)) volume := by
        have heq_rhs : (fun z' : ℝ => dzUpper d k α c a (x, z') * ((φ (x, z') : ℝ) : ℂ)) =
            fun z' => (closure V).indicator (dzUpper d k α c a) (x, z') * ((φ (x, z') : ℝ) : ℂ) := by
          ext z'
          by_cases hp : (x, z') ∈ closure V
          · rw [Set.indicator_of_mem hp]
          · have h0 : φ (x, z') = 0 := image_eq_zero_of_notMem_tsupport (fun h => hp (hφclV h))
            simp [h0]
        rw [heq_rhs]
        refine (hcont_rhs.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport ?_
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -Rφ) (b := Rφ)) fun z' hz' => ?_
        by_contra hnot
        have h0 : φ (x, z') = 0 := image_eq_zero_of_notMem_tsupport (hnot_ball z' hnot)
        exact hz' (by simp [h0])
      have hbot : Tendsto (fun z' : ℝ => u (x, z') * ((φ (x, z') : ℝ) : ℂ)) atBot (nhds 0) :=
        tendsto_const_nhds.congr' (Filter.eventually_of_mem (Iio_mem_atBot (-Rφ)) fun z' hz' => by
          have h0 : φ (x, z') = 0 := image_eq_zero_of_notMem_tsupport
            (hnot_ball z' (fun h => by linarith [h.1, Set.mem_Iio.mp hz']))
          simp [h0])
      have htop : Tendsto (fun z' : ℝ => u (x, z') * ((φ (x, z') : ℝ) : ℂ)) atTop (nhds 0) :=
        tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ioi_mem_atTop Rφ) fun z' hz' => by
          have h0 : φ (x, z') = 0 := image_eq_zero_of_notMem_tsupport
            (hnot_ball z' (fun h => by linarith [h.2, Set.mem_Ioi.mp hz']))
          simp [h0])
      have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul
        (u := fun z' => u (x, z')) (v := fun z' => ((φ (x, z') : ℝ) : ℂ))
        (u' := fun z' => dzUpper d k α c a (x, z'))
        (v' := fun z' => ((fderiv ℝ φ (x, z') (coordDir 1) : ℝ) : ℂ))
        (a' := 0) (b' := 0)
        (fun z hz => hderiv x z (hsupp_slice hz))
        (fun z _ => hdz_φ z)
        hint_uv' hint_u'v hbot htop
      have hrhs_ind : ∫ z' : ℝ, dzUpper d k α c a (x, z') * ((φ (x, z') : ℝ) : ℂ) =
          ∫ z' : ℝ, (closure V).indicator (dzUpper d k α c a) (x, z') * ((φ (x, z') : ℝ) : ℂ) := by
        congr 1; ext z'
        by_cases hp : (x, z') ∈ closure V
        · rw [Set.indicator_of_mem hp]
        · have h0 : φ (x, z') = 0 := image_eq_zero_of_notMem_tsupport (fun h => hp (hφclV h))
          simp [h0]
      rw [hrhs_ind] at hibp
      simpa using hibp
    have h2 := hwg 1 φ hφ_cd hφ_cs
    have heq_int : ∫ p, g p 1 * (φ p : ℂ) = ∫ p, (closure V).indicator (dzUpper d k α c a) p * (φ p : ℂ) :=
      neg_inj.mp (h2.symm.trans h1)
    obtain ⟨Rφ, hRφ⟩ := hφ_cs.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
    obtain ⟨Mφ, hMφ⟩ := hφ_cd.continuous.bounded_above_of_compact_support hφ_cs
    have hi1 : Integrable (fun p => g p 1 * (φ p : ℂ)) volume := by
      have : (fun p => g p 1 * (φ p : ℂ)) = fun p => (φ p : ℂ) * g p 1 := by ext p; ring
      rw [this]
      refine integrable_mul_bounded_compact (hg 1) (R := Rφ)
        (Complex.continuous_ofReal.comp hφ_cd.continuous).aestronglyMeasurable
        ⟨Mφ, fun p => by simpa [Complex.norm_real] using hMφ p⟩ fun p hp => by
          have h0 : φ p = 0 := image_eq_zero_of_notMem_tsupport (fun h => hp (hRφ h))
          simp [h0]
    have hi2 : Integrable (fun p => (closure V).indicator (dzUpper d k α c a) p * (φ p : ℂ)) volume := by
      have : (fun p => (closure V).indicator (dzUpper d k α c a) p * (φ p : ℂ)) =
          fun p => (φ p : ℂ) * (closure V).indicator (dzUpper d k α c a) p := by ext p; ring
      rw [this]
      refine integrable_mul_bounded_compact hdz_mem (R := Rφ)
        (Complex.continuous_ofReal.comp hφ_cd.continuous).aestronglyMeasurable
        ⟨Mφ, fun p => by simpa [Complex.norm_real] using hMφ p⟩ fun p hp => by
          have h0 : φ p = 0 := image_eq_zero_of_notMem_tsupport (fun h => hp (hRφ h))
          simp [h0]
    have hsub : (fun p => v p * (φ p : ℂ)) =
        fun p => g p 1 * (φ p : ℂ) - (closure V).indicator (dzUpper d k α c a) p * (φ p : ℂ) := by
      ext p; simp [v]; ring
    rw [hsub, integral_sub hi1 hi2, heq_int, sub_self]
  have hae := ae_eq_zero_on_compact_of_integral_mul_test_eq_zero hv_mem hV_open hK hKV hzero
  rw [ae_restrict_iff' hK.measurableSet] at hae ⊢
  filter_upwards [hae] with p hp hmem
  have hpcl : p ∈ closure V := subset_closure (hKV hmem)
  have hv0 : v p = 0 := hp hmem
  simp only [v, Set.indicator_of_mem hpcl, sub_eq_zero] at hv0
  exact hv0

lemma integral_exp_two_pi_int {d : ℝ} (hd : 0 < d) (n : ℤ) :
    ∫ x in (0 : ℝ)..d, Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) / d : ℝ) : ℂ) * (x : ℂ)) =
      if n = 0 then (d : ℂ) else 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [if_neg hn]
    set ω : ℂ := Complex.I * ((2 * Real.pi * (n : ℝ) / d : ℝ) : ℂ)
    have hω : ω ≠ 0 := by
      simp only [ω, ne_eq, mul_eq_zero, Complex.I_ne_zero, false_or, Complex.ofReal_eq_zero]
      have h1 : (2 : ℝ) * Real.pi * (n : ℝ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (Int.cast_ne_zero.mpr hn)
      exact div_ne_zero h1 hd.ne'
    let F : ℝ → ℂ := fun x => Complex.exp (ω * (x : ℂ)) / ω
    have hF : ∀ x ∈ Set.uIcc (0 : ℝ) d, HasDerivAt F (Complex.exp (ω * (x : ℂ))) x := by
      intro x _
      have h1 : HasDerivAt (fun y : ℝ => ω * (y : ℂ)) ω x := by
        simpa using Complex.ofRealCLM.hasDerivAt.const_mul ω
      have h2 := h1.cexp.div_const ω
      simpa [F, mul_div_cancel_right₀ _ hω] using h2
    have hcont : Continuous (fun x : ℝ => Complex.exp (ω * (x : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable 0 d)]
    have hωd : ω * (d : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
      have hd0 : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
      simp only [ω]; push_cast; field_simp [hd0]
    simp [F, hωd, Complex.exp_int_mul_two_pi_mul_I]

lemma intervalIntegral_tsum_of_norm_le {d : ℝ} (hd : 0 < d) {f : ℤ → ℝ → ℂ} {M : ℤ → ℝ}
    (hf_cont : ∀ m, Continuous (f m))
    (hM_sum : Summable M) (hM_nonneg : ∀ m, 0 ≤ M m)
    (hle : ∀ m, ∀ x ∈ Set.Ioc 0 d, ‖f m x‖ ≤ M m) :
    ∫ x in (0 : ℝ)..d, (∑' m : ℤ, f m x) = ∑' m : ℤ, ∫ x in (0 : ℝ)..d, f m x := by
  simp_rw [intervalIntegral.integral_of_le hd.le]
  refine MeasureTheory.integral_tsum (fun m => (hf_cont m).aestronglyMeasurable) ?_
  have hbound : ∀ m : ℤ, ∫⁻ x, ‖f m x‖ₑ ∂(volume.restrict (Set.Ioc 0 d)) ≤
      ENNReal.ofReal (M m) * ENNReal.ofReal d := by
    intro m
    calc ∫⁻ x, ‖f m x‖ₑ ∂(volume.restrict (Set.Ioc 0 d))
        ≤ ∫⁻ _, ENNReal.ofReal (M m) ∂(volume.restrict (Set.Ioc 0 d)) := by
          refine lintegral_mono_ae ?_
          rw [ae_restrict_iff' measurableSet_Ioc]
          refine ae_of_all _ fun x hx => ?_
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hle m x hx)
      _ = ENNReal.ofReal (M m) * volume (Set.Ioc (0 : ℝ) d) := by
          rw [lintegral_const, Measure.restrict_apply_univ]
      _ = ENNReal.ofReal (M m) * ENNReal.ofReal d := by
          rw [Real.volume_Ioc, sub_zero]
  have hlt : ∑' m : ℤ, ∫⁻ x, ‖f m x‖ₑ ∂(volume.restrict (Set.Ioc 0 d)) < ⊤ := by
    calc ∑' m : ℤ, ∫⁻ x, ‖f m x‖ₑ ∂(volume.restrict (Set.Ioc 0 d))
        ≤ ∑' m : ℤ, ENNReal.ofReal (M m) * ENNReal.ofReal d := ENNReal.tsum_le_tsum hbound
      _ = (∑' m : ℤ, ENNReal.ofReal (M m)) * ENNReal.ofReal d := ENNReal.tsum_mul_right
      _ = ENNReal.ofReal (∑' m : ℤ, M m) * ENNReal.ofReal d := by
          rw [ENNReal.ofReal_tsum_of_nonneg hM_nonneg hM_sum]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  exact hlt.ne

lemma rayleigh_upper_wronskian {d k h α : ℝ} (hd : 0 < d) (hk : 0 < k)
    {u₁ u₂ : ℝ × ℝ → ℂ} {c₁ c₂ : ℂ} {a₁ a₂ : ℤ → ℂ}
    (hup₁ : ∀ x z : ℝ, h < z →
      HasSum (fun m : ℤ => a₁ m * upMode d k α m (x, z))
        (u₁ (x, z) - c₁ * downMode d k α 0 (x, z)))
    (hup₂ : ∀ x z : ℝ, h < z →
      HasSum (fun m : ℤ => a₂ m * upMode d k (-α) m (x, z))
        (u₂ (x, z) - c₂ * downMode d k (-α) 0 (x, z)))
    {z : ℝ} (hz : |h| + 1 + 1 / 2 < z) :
    ∫ x in (0 : ℝ)..d,
      (u₁ (x, z) * dzUpper d k (-α) c₂ a₂ (x, z) - u₂ (x, z) * dzUpper d k α c₁ a₁ (x, z)) =
      2 * Complex.I * kzOf k α * (d : ℂ) * (c₁ * a₂ 0 - c₂ * a₁ 0) := by
  set h₀ : ℝ := |h| + 1
  have hh₀ : h < h₀ := by linarith [le_abs_self h]
  have hz' : h₀ + 1 / 2 ≤ z := le_of_lt hz
  obtain ⟨M₁, hM₁_sum, hM₁_nn, hM₁⟩ := rayleigh_upper_bound hd hk (hup₁ 0 h₀ hh₀).summable
  obtain ⟨M₂, hM₂_sum, hM₂_nn, hM₂⟩ := rayleigh_upper_bound hd hk (hup₂ 0 h₀ hh₀).summable
  set β₀ : ℂ := kzOf k α
  have hβ₀_neg : kzOf k (-α) = β₀ := kzOf_neg k α
  let D₁ : ℝ → ℂ := fun x => downMode d k α 0 (x, z)
  let D₂ : ℝ → ℂ := fun x => downMode d k (-α) 0 (x, z)
  let S₁ : ℝ → ℂ := fun x => ∑' m : ℤ, a₁ m * upMode d k α m (x, z)
  let S₂ : ℝ → ℂ := fun x => ∑' n : ℤ, a₂ n * upMode d k (-α) n (x, z)
  let S₁' : ℝ → ℂ := fun x => ∑' m : ℤ, (Complex.I * kzOf k (kxm d α m)) * (a₁ m * upMode d k α m (x, z))
  let S₂' : ℝ → ℂ := fun x => ∑' n : ℤ, (Complex.I * kzOf k (kxm d (-α) n)) * (a₂ n * upMode d k (-α) n (x, z))
  have hu₁_eq : ∀ x, u₁ (x, z) = c₁ * D₁ x + S₁ x := fun x => by
    have := (hup₁ x z (by linarith)).tsum_eq; linear_combination -this
  have hu₂_eq : ∀ x, u₂ (x, z) = c₂ * D₂ x + S₂ x := fun x => by
    have := (hup₂ x z (by linarith)).tsum_eq; linear_combination -this
  have hdz₁_eq : ∀ x, dzUpper d k α c₁ a₁ (x, z) = (-Complex.I * β₀) * (c₁ * D₁ x) + S₁' x := fun _ => rfl
  have hdz₂_eq : ∀ x, dzUpper d k (-α) c₂ a₂ (x, z) = (-Complex.I * β₀) * (c₂ * D₂ x) + S₂' x := fun _ => by
    simp only [dzUpper, hβ₀_neg, D₂, S₂']
  have hcont_S₁ : Continuous S₁ := continuous_tsum
    (fun m => continuous_const.mul ((continuous_upMode d k α m).comp (continuous_id.prodMk continuous_const)))
    hM₁_sum (fun m x => (hM₁ m x z hz').1)
  have hcont_S₂ : Continuous S₂ := continuous_tsum
    (fun n => continuous_const.mul ((continuous_upMode d k (-α) n).comp (continuous_id.prodMk continuous_const)))
    hM₂_sum (fun n x => (hM₂ n x z hz').1)
  have hcont_S₁' : Continuous S₁' := continuous_tsum
    (fun m => continuous_const.mul (continuous_const.mul ((continuous_upMode d k α m).comp (continuous_id.prodMk continuous_const))))
    hM₁_sum (fun m x => (hM₁ m x z hz').2)
  have hcont_S₂' : Continuous S₂' := continuous_tsum
    (fun n => continuous_const.mul (continuous_const.mul ((continuous_upMode d k (-α) n).comp (continuous_id.prodMk continuous_const))))
    hM₂_sum (fun n x => (hM₂ n x z hz').2)
  have hcont_D₁ : Continuous D₁ := (continuous_downMode d k α 0).comp (continuous_id.prodMk continuous_const)
  have hcont_D₂ : Continuous D₂ := (continuous_downMode d k (-α) 0).comp (continuous_id.prodMk continuous_const)
  have hsplit : (fun x => u₁ (x, z) * dzUpper d k (-α) c₂ a₂ (x, z) -
        u₂ (x, z) * dzUpper d k α c₁ a₁ (x, z)) =
      fun x => (c₁ * D₁ x * S₂' x + Complex.I * β₀ * c₁ * D₁ x * S₂ x) -
        (c₂ * D₂ x * S₁' x + Complex.I * β₀ * c₂ * D₂ x * S₁ x) +
        (S₁ x * S₂' x - S₂ x * S₁' x) := by
    ext x; rw [hu₁_eq x, hu₂_eq x, hdz₁_eq x, hdz₂_eq x]; ring
  rw [hsplit]
  have hiA : IntervalIntegrable (fun x => c₁ * D₁ x * S₂' x + Complex.I * β₀ * c₁ * D₁ x * S₂ x) volume 0 d :=
    (((continuous_const.mul hcont_D₁).mul hcont_S₂').add ((continuous_const.mul hcont_D₁).mul hcont_S₂)).intervalIntegrable 0 d
  have hiB : IntervalIntegrable (fun x => c₂ * D₂ x * S₁' x + Complex.I * β₀ * c₂ * D₂ x * S₁ x) volume 0 d :=
    (((continuous_const.mul hcont_D₂).mul hcont_S₁').add ((continuous_const.mul hcont_D₂).mul hcont_S₁)).intervalIntegrable 0 d
  have hiC : IntervalIntegrable (fun x => S₁ x * S₂' x - S₂ x * S₁' x) volume 0 d :=
    ((hcont_S₁.mul hcont_S₂').sub (hcont_S₂.mul hcont_S₁')).intervalIntegrable 0 d
  rw [intervalIntegral.integral_add (hiA.sub hiB) hiC, intervalIntegral.integral_sub hiA hiB]
  have hD₁_norm : ∀ x : ℝ, ‖D₁ x‖ = ‖Complex.exp (-Complex.I * β₀ * (z : ℂ))‖ := fun x => by
    simp only [D₁, downMode, kxm_zero]
    have hre : Complex.I * ((α : ℂ) * (x : ℂ) - β₀ * (z : ℂ)) =
        Complex.I * ((α * x : ℝ) : ℂ) + (-Complex.I * β₀ * (z : ℂ)) := by push_cast; ring
    rw [hre, Complex.exp_add, norm_mul, norm_exp_I_ofReal, one_mul]
  have hD₂_norm : ∀ x : ℝ, ‖D₂ x‖ = ‖Complex.exp (-Complex.I * β₀ * (z : ℂ))‖ := fun x => by
    simp only [D₂, downMode, kxm_zero, hβ₀_neg]
    have hre : Complex.I * (((-α : ℝ) : ℂ) * (x : ℂ) - β₀ * (z : ℂ)) =
        Complex.I * (((-α) * x : ℝ) : ℂ) + (-Complex.I * β₀ * (z : ℂ)) := by push_cast; ring
    rw [hre, Complex.exp_add, norm_mul, norm_exp_I_ofReal, one_mul]
  have hIntA : ∫ x in (0 : ℝ)..d, (c₁ * D₁ x * S₂' x + Complex.I * β₀ * c₁ * D₁ x * S₂ x) =
      2 * Complex.I * β₀ * (d : ℂ) * (c₁ * a₂ 0) := by
    have hcomb : (fun x => c₁ * D₁ x * S₂' x + Complex.I * β₀ * c₁ * D₁ x * S₂ x) =
        fun x => ∑' n : ℤ, (c₁ * (Complex.I * kzOf k (kxm d (-α) n) + Complex.I * β₀) * a₂ n) *
          (D₁ x * upMode d k (-α) n (x, z)) := by
      ext x
      have hs2 : Summable (fun n : ℤ => a₂ n * upMode d k (-α) n (x, z)) :=
        Summable.of_norm_bounded hM₂_sum fun n => (hM₂ n x z hz').1
      have hs2' : Summable (fun n : ℤ => (Complex.I * kzOf k (kxm d (-α) n)) * (a₂ n * upMode d k (-α) n (x, z))) :=
        Summable.of_norm_bounded hM₂_sum fun n => (hM₂ n x z hz').2
      simp only [S₂, S₂', ← tsum_mul_left]
      rw [← Summable.tsum_add (hs2'.mul_left (c₁ * D₁ x)) (hs2.mul_left (Complex.I * β₀ * c₁ * D₁ x))]
      congr 1; ext n; ring
    rw [hcomb]
    set KD : ℝ := ‖Complex.exp (-Complex.I * β₀ * (z : ℂ))‖
    have hts := intervalIntegral_tsum_of_norm_le hd
      (f := fun n x => (c₁ * (Complex.I * kzOf k (kxm d (-α) n) + Complex.I * β₀) * a₂ n) *
          (D₁ x * upMode d k (-α) n (x, z)))
      (M := fun n => (‖c₁‖ * KD * (1 + ‖β₀‖)) * M₂ n)
      (fun n => continuous_const.mul (hcont_D₁.mul ((continuous_upMode d k (-α) n).comp (continuous_id.prodMk continuous_const))))
      (hM₂_sum.mul_left _) (fun n => mul_nonneg (by positivity) (hM₂_nn n)) (fun n x _ => by
        have hre : (c₁ * (Complex.I * kzOf k (kxm d (-α) n) + Complex.I * β₀) * a₂ n) *
            (D₁ x * upMode d k (-α) n (x, z)) =
          c₁ * D₁ x * (Complex.I * kzOf k (kxm d (-α) n) * (a₂ n * upMode d k (-α) n (x, z)) +
            Complex.I * β₀ * (a₂ n * upMode d k (-α) n (x, z))) := by ring
        rw [hre, norm_mul, norm_mul, hD₁_norm x]
        have htri : ‖Complex.I * kzOf k (kxm d (-α) n) * (a₂ n * upMode d k (-α) n (x, z)) +
              Complex.I * β₀ * (a₂ n * upMode d k (-α) n (x, z))‖ ≤ (1 + ‖β₀‖) * M₂ n := by
          calc _ ≤ ‖Complex.I * kzOf k (kxm d (-α) n) * (a₂ n * upMode d k (-α) n (x, z))‖ +
                    ‖Complex.I * β₀ * (a₂ n * upMode d k (-α) n (x, z))‖ := norm_add_le _ _
            _ ≤ M₂ n + ‖β₀‖ * M₂ n := by
                refine add_le_add (hM₂ n x z hz').2 ?_
                rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
                exact mul_le_mul_of_nonneg_left (hM₂ n x z hz').1 (norm_nonneg _)
            _ = (1 + ‖β₀‖) * M₂ n := by ring
        calc ‖c₁‖ * KD * ‖_‖ ≤ ‖c₁‖ * KD * ((1 + ‖β₀‖) * M₂ n) :=
              mul_le_mul_of_nonneg_left htri (by positivity)
          _ = ‖c₁‖ * KD * (1 + ‖β₀‖) * M₂ n := by ring)
    rw [hts]
    have hterm : ∀ n : ℤ, ∫ x in (0 : ℝ)..d,
        (c₁ * (Complex.I * kzOf k (kxm d (-α) n) + Complex.I * β₀) * a₂ n) *
          (D₁ x * upMode d k (-α) n (x, z)) =
        if n = 0 then 2 * Complex.I * β₀ * (d : ℂ) * (c₁ * a₂ 0) else 0 := by
      intro n
      have hprod : ∀ x : ℝ, D₁ x * upMode d k (-α) n (x, z) =
          Complex.exp (Complex.I * (kzOf k (kxm d (-α) n) - β₀) * (z : ℂ)) *
          Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) / d : ℝ) : ℂ) * (x : ℂ)) := fun x => by
        simp only [D₁, downMode, upMode, kxm, β₀]
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      simp_rw [hprod, ← mul_assoc, intervalIntegral.integral_const_mul, integral_exp_two_pi_int hd n]
      split_ifs with hn
      · subst hn; simp [kxm_zero, hβ₀_neg]; ring
      · simp
    simp_rw [hterm, tsum_ite_eq]
  have hIntB : ∫ x in (0 : ℝ)..d, (c₂ * D₂ x * S₁' x + Complex.I * β₀ * c₂ * D₂ x * S₁ x) =
      2 * Complex.I * β₀ * (d : ℂ) * (c₂ * a₁ 0) := by
    have hcomb : (fun x => c₂ * D₂ x * S₁' x + Complex.I * β₀ * c₂ * D₂ x * S₁ x) =
        fun x => ∑' m : ℤ, (c₂ * (Complex.I * kzOf k (kxm d α m) + Complex.I * β₀) * a₁ m) *
          (D₂ x * upMode d k α m (x, z)) := by
      ext x
      have hs1 : Summable (fun m : ℤ => a₁ m * upMode d k α m (x, z)) :=
        Summable.of_norm_bounded hM₁_sum fun m => (hM₁ m x z hz').1
      have hs1' : Summable (fun m : ℤ => (Complex.I * kzOf k (kxm d α m)) * (a₁ m * upMode d k α m (x, z))) :=
        Summable.of_norm_bounded hM₁_sum fun m => (hM₁ m x z hz').2
      simp only [S₁, S₁', ← tsum_mul_left]
      rw [← Summable.tsum_add (hs1'.mul_left (c₂ * D₂ x)) (hs1.mul_left (Complex.I * β₀ * c₂ * D₂ x))]
      congr 1; ext m; ring
    rw [hcomb]
    set KD : ℝ := ‖Complex.exp (-Complex.I * β₀ * (z : ℂ))‖
    have hts := intervalIntegral_tsum_of_norm_le hd
      (f := fun m x => (c₂ * (Complex.I * kzOf k (kxm d α m) + Complex.I * β₀) * a₁ m) *
          (D₂ x * upMode d k α m (x, z)))
      (M := fun m => (‖c₂‖ * KD * (1 + ‖β₀‖)) * M₁ m)
      (fun m => continuous_const.mul (hcont_D₂.mul ((continuous_upMode d k α m).comp (continuous_id.prodMk continuous_const))))
      (hM₁_sum.mul_left _) (fun m => mul_nonneg (by positivity) (hM₁_nn m)) (fun m x _ => by
        have hre : (c₂ * (Complex.I * kzOf k (kxm d α m) + Complex.I * β₀) * a₁ m) *
            (D₂ x * upMode d k α m (x, z)) =
          c₂ * D₂ x * (Complex.I * kzOf k (kxm d α m) * (a₁ m * upMode d k α m (x, z)) +
            Complex.I * β₀ * (a₁ m * upMode d k α m (x, z))) := by ring
        rw [hre, norm_mul, norm_mul, hD₂_norm x]
        have htri : ‖Complex.I * kzOf k (kxm d α m) * (a₁ m * upMode d k α m (x, z)) +
              Complex.I * β₀ * (a₁ m * upMode d k α m (x, z))‖ ≤ (1 + ‖β₀‖) * M₁ m := by
          calc _ ≤ ‖Complex.I * kzOf k (kxm d α m) * (a₁ m * upMode d k α m (x, z))‖ +
                    ‖Complex.I * β₀ * (a₁ m * upMode d k α m (x, z))‖ := norm_add_le _ _
            _ ≤ M₁ m + ‖β₀‖ * M₁ m := by
                refine add_le_add (hM₁ m x z hz').2 ?_
                rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
                exact mul_le_mul_of_nonneg_left (hM₁ m x z hz').1 (norm_nonneg _)
            _ = (1 + ‖β₀‖) * M₁ m := by ring
        calc ‖c₂‖ * KD * ‖_‖ ≤ ‖c₂‖ * KD * ((1 + ‖β₀‖) * M₁ m) :=
              mul_le_mul_of_nonneg_left htri (by positivity)
          _ = ‖c₂‖ * KD * (1 + ‖β₀‖) * M₁ m := by ring)
    rw [hts]
    have hterm : ∀ m : ℤ, ∫ x in (0 : ℝ)..d,
        (c₂ * (Complex.I * kzOf k (kxm d α m) + Complex.I * β₀) * a₁ m) *
          (D₂ x * upMode d k α m (x, z)) =
        if m = 0 then 2 * Complex.I * β₀ * (d : ℂ) * (c₂ * a₁ 0) else 0 := by
      intro m
      have hprod : ∀ x : ℝ, D₂ x * upMode d k α m (x, z) =
          Complex.exp (Complex.I * (kzOf k (kxm d α m) - β₀) * (z : ℂ)) *
          Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) / d : ℝ) : ℂ) * (x : ℂ)) := fun x => by
        simp only [D₂, downMode, upMode, kxm, β₀]
        rw [show kzOf k (-α + 2 * Real.pi * (0 : ℤ) / d) = kzOf k α by simp [kzOf_neg]]
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      simp_rw [hprod, ← mul_assoc, intervalIntegral.integral_const_mul, integral_exp_two_pi_int hd m]
      split_ifs with hm
      · subst hm; simp [kxm_zero, β₀]; ring
      · simp
    simp_rw [hterm, tsum_ite_eq]
  have hIntC : ∫ x in (0 : ℝ)..d, (S₁ x * S₂' x - S₂ x * S₁' x) = 0 := by
    set K₂ : ℝ := ∑' n : ℤ, M₂ n
    have hK₂_nn : 0 ≤ K₂ := tsum_nonneg hM₂_nn
    have hS₂_le : ∀ x : ℝ, ‖S₂ x‖ ≤ K₂ := fun x =>
      have hs : Summable (fun n : ℤ => ‖a₂ n * upMode d k (-α) n (x, z)‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => (hM₂ n x z hz').1) hM₂_sum
      le_trans (norm_tsum_le_tsum_norm hs)
        (hs.tsum_le_tsum (fun n => (hM₂ n x z hz').1) hM₂_sum)
    have hS₂'_le : ∀ x : ℝ, ‖S₂' x‖ ≤ K₂ := fun x =>
      have hs : Summable (fun n : ℤ => ‖Complex.I * kzOf k (kxm d (-α) n) * (a₂ n * upMode d k (-α) n (x, z))‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => (hM₂ n x z hz').2) hM₂_sum
      le_trans (norm_tsum_le_tsum_norm hs)
        (hs.tsum_le_tsum (fun n => (hM₂ n x z hz').2) hM₂_sum)
    have hexp_C : (fun x => S₁ x * S₂' x - S₂ x * S₁' x) =
        fun x => ∑' m : ℤ, (a₁ m * upMode d k α m (x, z) * S₂' x -
          S₂ x * ((Complex.I * kzOf k (kxm d α m)) * (a₁ m * upMode d k α m (x, z)))) := by
      ext x
      have hs1 : Summable (fun m : ℤ => a₁ m * upMode d k α m (x, z)) :=
        Summable.of_norm_bounded hM₁_sum fun m => (hM₁ m x z hz').1
      have hs1' : Summable (fun m : ℤ => (Complex.I * kzOf k (kxm d α m)) * (a₁ m * upMode d k α m (x, z))) :=
        Summable.of_norm_bounded hM₁_sum fun m => (hM₁ m x z hz').2
      simp only [S₁, S₁']
      rw [← tsum_mul_right, ← tsum_mul_left,
        ← Summable.tsum_sub (hs1.mul_right (S₂' x)) (hs1'.mul_left (S₂ x))]
    rw [hexp_C]
    rw [intervalIntegral_tsum_of_norm_le hd
      (f := fun m x => a₁ m * upMode d k α m (x, z) * S₂' x -
        S₂ x * (Complex.I * kzOf k (kxm d α m) * (a₁ m * upMode d k α m (x, z))))
      (M := fun m => 2 * K₂ * M₁ m)
      (fun m => ((continuous_const.mul ((continuous_upMode d k α m).comp (continuous_id.prodMk continuous_const))).mul hcont_S₂').sub
        (hcont_S₂.mul (continuous_const.mul (continuous_const.mul ((continuous_upMode d k α m).comp (continuous_id.prodMk continuous_const))))))
      (hM₁_sum.mul_left _) (fun m => mul_nonneg (by positivity) (hM₁_nn m)) (fun m x _ => by
        calc ‖a₁ m * upMode d k α m (x, z) * S₂' x -
              S₂ x * (Complex.I * kzOf k (kxm d α m) * (a₁ m * upMode d k α m (x, z)))‖
            ≤ ‖(a₁ m * upMode d k α m (x, z)) * S₂' x‖ +
              ‖S₂ x * (Complex.I * kzOf k (kxm d α m) * (a₁ m * upMode d k α m (x, z)))‖ := norm_sub_le _ _
          _ ≤ M₁ m * K₂ + K₂ * M₁ m := by
              rw [norm_mul (a₁ m * upMode d k α m (x, z)), norm_mul (S₂ x)]
              exact add_le_add (mul_le_mul (hM₁ m x z hz').1 (hS₂'_le x) (norm_nonneg _) (hM₁_nn m))
                (mul_le_mul (hS₂_le x) (hM₁ m x z hz').2 (norm_nonneg _) hK₂_nn)
          _ = 2 * K₂ * M₁ m := by ring)]
    have hzero_m : ∀ m : ℤ, ∫ (x : ℝ) in (0 : ℝ)..d,
        (a₁ m * upMode d k α m (x, z) * S₂' x -
          S₂ x * (Complex.I * kzOf k (kxm d α m) * (a₁ m * upMode d k α m (x, z)))) = 0 := by
      intro m
      have hexp_m : (fun x => a₁ m * upMode d k α m (x, z) * S₂' x -
            S₂ x * (Complex.I * kzOf k (kxm d α m) * (a₁ m * upMode d k α m (x, z)))) =
          fun x => ∑' n : ℤ,
            (a₁ m * a₂ n * (Complex.I * kzOf k (kxm d (-α) n) - Complex.I * kzOf k (kxm d α m))) *
              (upMode d k α m (x, z) * upMode d k (-α) n (x, z)) := by
        ext x
        have hs2 : Summable (fun n : ℤ => a₂ n * upMode d k (-α) n (x, z)) :=
          Summable.of_norm_bounded hM₂_sum fun n => (hM₂ n x z hz').1
        have hs2' : Summable (fun n : ℤ => (Complex.I * kzOf k (kxm d (-α) n)) * (a₂ n * upMode d k (-α) n (x, z))) :=
          Summable.of_norm_bounded hM₂_sum fun n => (hM₂ n x z hz').2
        simp only [S₂, S₂', ← tsum_mul_left, ← tsum_mul_right]
        rw [← Summable.tsum_sub (hs2'.mul_left (a₁ m * upMode d k α m (x, z)))
          (hs2.mul_right (Complex.I * kzOf k (kxm d α m) * (a₁ m * upMode d k α m (x, z))))]
        congr 1; ext n; ring
      rw [hexp_m]
      rw [intervalIntegral_tsum_of_norm_le hd
        (f := fun n x => (a₁ m * a₂ n * (Complex.I * kzOf k (kxm d (-α) n) - Complex.I * kzOf k (kxm d α m))) *
          (upMode d k α m (x, z) * upMode d k (-α) n (x, z)))
        (M := fun n => 2 * M₁ m * M₂ n)
        (fun n => continuous_const.mul (((continuous_upMode d k α m).comp (continuous_id.prodMk continuous_const)).mul
          ((continuous_upMode d k (-α) n).comp (continuous_id.prodMk continuous_const))))
        (hM₂_sum.mul_left _) (fun n => mul_nonneg (mul_nonneg (by norm_num) (hM₁_nn m)) (hM₂_nn n)) (fun n x _ => by
          have hre : (a₁ m * a₂ n * (Complex.I * kzOf k (kxm d (-α) n) - Complex.I * kzOf k (kxm d α m))) *
                (upMode d k α m (x, z) * upMode d k (-α) n (x, z)) =
              (a₁ m * upMode d k α m (x, z)) * (Complex.I * kzOf k (kxm d (-α) n) * (a₂ n * upMode d k (-α) n (x, z))) -
              (Complex.I * kzOf k (kxm d α m) * (a₁ m * upMode d k α m (x, z))) * (a₂ n * upMode d k (-α) n (x, z)) := by
            ring
          rw [hre]
          calc ‖_ - _‖ ≤ ‖(a₁ m * upMode d k α m (x, z)) * (Complex.I * kzOf k (kxm d (-α) n) * (a₂ n * upMode d k (-α) n (x, z)))‖ +
                ‖(Complex.I * kzOf k (kxm d α m) * (a₁ m * upMode d k α m (x, z))) * (a₂ n * upMode d k (-α) n (x, z))‖ :=
                  norm_sub_le _ _
            _ ≤ M₁ m * M₂ n + M₁ m * M₂ n := by
                rw [norm_mul (a₁ m * upMode d k α m (x, z)),
                  norm_mul (Complex.I * kzOf k (kxm d α m) * (a₁ m * upMode d k α m (x, z)))]
                exact add_le_add (mul_le_mul (hM₁ m x z hz').1 (hM₂ n x z hz').2 (norm_nonneg _) (hM₁_nn m))
                  (mul_le_mul (hM₁ m x z hz').2 (hM₂ n x z hz').1 (norm_nonneg _) (hM₁_nn m))
            _ = 2 * M₁ m * M₂ n := by ring)]
      have hzero_n : ∀ n : ℤ, ∫ (x : ℝ) in (0 : ℝ)..d,
          (a₁ m * a₂ n * (Complex.I * kzOf k (kxm d (-α) n) - Complex.I * kzOf k (kxm d α m))) *
            (upMode d k α m (x, z) * upMode d k (-α) n (x, z)) = 0 := by
        intro n
        have hprod : ∀ x : ℝ, upMode d k α m (x, z) * upMode d k (-α) n (x, z) =
            Complex.exp (Complex.I * (kzOf k (kxm d α m) + kzOf k (kxm d (-α) n)) * (z : ℂ)) *
            Complex.exp (Complex.I * ((2 * Real.pi * ((m + n : ℤ) : ℝ) / d : ℝ) : ℂ) * (x : ℂ)) := fun x => by
          simp only [upMode, kxm]
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1; push_cast; ring
        simp_rw [hprod, ← mul_assoc, intervalIntegral.integral_const_mul, integral_exp_two_pi_int hd (m + n)]
        split_ifs with hmn
        · have hneq : n = -m := eq_neg_of_add_eq_zero_right hmn
          rw [hneq, kzOf_kxm_neg_neg, sub_self, mul_zero, zero_mul, zero_mul]
        · simp
      simp_rw [hzero_n, tsum_zero]
    simp_rw [hzero_m, tsum_zero]
  rw [hIntA, hIntB, hIntC]
  ring

lemma weakGrad_flip_z {u : ℝ × ℝ → ℂ} {g : ℝ × ℝ → Fin 2 → ℂ}
    (hwg : ∀ (i : Fin 2) (φ : ℝ × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ p, u p * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ) = -∫ p, g p i * ((φ p : ℝ) : ℂ))
    (φ : ℝ × ℝ → ℝ) (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cs : HasCompactSupport φ) :
    ∫ p : ℝ × ℝ, u (p.1, -p.2) * ((fderiv ℝ φ p (coordDir 1) : ℝ) : ℂ) =
      -∫ p : ℝ × ℝ, (-g (p.1, -p.2) 1) * ((φ p : ℝ) : ℂ) := by
  let flip : ℝ × ℝ ≃ₜ ℝ × ℝ := (Homeomorph.refl ℝ).prodCongr (Homeomorph.neg ℝ)
  have hflip : ∀ p : ℝ × ℝ, flip p = (p.1, -p.2) := fun _ => rfl
  have hmp : MeasurePreserving flip volume volume :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  let φf : ℝ × ℝ → ℝ := fun p => φ (p.1, -p.2)
  have hφf_cd : ContDiff ℝ (⊤ : ℕ∞) φf := hφ_cd.comp (contDiff_fst.prodMk contDiff_snd.neg)
  have hφf_cs : HasCompactSupport φf := hφ_cs.comp_homeomorph flip
  have hφf_fd : ∀ p : ℝ × ℝ, fderiv ℝ φf p (coordDir 1) = -fderiv ℝ φ (p.1, -p.2) (coordDir 1) := by
    intro p
    have h1 : HasFDerivAt φ (fderiv ℝ φ (p.1, -p.2)) (p.1, -p.2) :=
      (hφ_cd.differentiable (by simp) _).hasFDerivAt
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => (q.1, -q.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))) p :=
      hasFDerivAt_fst.prodMk hasFDerivAt_snd.neg
    have h3 : HasFDerivAt φf ((fderiv ℝ φ (p.1, -p.2)).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ)))) p :=
      h1.comp p h2
    rw [h3.fderiv]
    have hdir : ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))) (coordDir 1) =
        -coordDir 1 := by simp [coordDir]
    rw [ContinuousLinearMap.comp_apply, hdir, map_neg]
  have hchg1 : ∫ p : ℝ × ℝ, u (p.1, -p.2) * ((fderiv ℝ φ p (coordDir 1) : ℝ) : ℂ) =
      ∫ p : ℝ × ℝ, u p * ((fderiv ℝ φ (p.1, -p.2) (coordDir 1) : ℝ) : ℂ) := by
    have h := hmp.integral_comp flip.measurableEmbedding
      (fun p : ℝ × ℝ => u p * ((fderiv ℝ φ (p.1, -p.2) (coordDir 1) : ℝ) : ℂ))
    simpa [hflip] using h
  have hchg2 : ∫ p : ℝ × ℝ, (-g (p.1, -p.2) 1) * ((φ p : ℝ) : ℂ) =
      -∫ p : ℝ × ℝ, g p 1 * ((φf p : ℝ) : ℂ) := by
    have h := hmp.integral_comp flip.measurableEmbedding
      (fun p : ℝ × ℝ => (-g p 1) * ((φf p : ℝ) : ℂ))
    have h1 : ∫ p : ℝ × ℝ, (-g (p.1, -p.2) 1) * ((φ p : ℝ) : ℂ) =
        ∫ p : ℝ × ℝ, (-g p 1) * ((φf p : ℝ) : ℂ) := by
      simpa [hflip, φf] using h
    rw [h1, ← integral_neg]
    congr 1; ext p; ring
  rw [hchg1, hchg2]
  have hweak := hwg 1 φf hφf_cd hφf_cs
  have hrew : ∫ p : ℝ × ℝ, u p * ((fderiv ℝ φf p (coordDir 1) : ℝ) : ℂ) =
      -∫ p : ℝ × ℝ, u p * ((fderiv ℝ φ (p.1, -p.2) (coordDir 1) : ℝ) : ℂ) := by
    rw [← integral_neg]; congr 1; ext p; rw [hφf_fd p]; push_cast; ring
  rw [hrew] at hweak
  rw [neg_neg]
  exact neg_inj.mp hweak

lemma memLp_flip_z {f : ℝ × ℝ → ℂ}
    (hf : ∀ R : ℝ, MemLp f 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R))) (R : ℝ) :
    MemLp (fun p : ℝ × ℝ => f (p.1, -p.2)) 2
      (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)) := by
  let flip : ℝ × ℝ ≃ₜ ℝ × ℝ := (Homeomorph.refl ℝ).prodCongr (Homeomorph.neg ℝ)
  have hmp : MeasurePreserving flip volume volume :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  have h1 := memLp_indicator_closedBall hf R
  have h2 : MemLp (fun p : ℝ × ℝ => (Metric.closedBall (0 : ℝ × ℝ) R).indicator f (flip p)) 2 volume :=
    h1.comp_measurePreserving hmp
  refine (h2.restrict (Metric.closedBall (0 : ℝ × ℝ) R)).ae_eq ?_
  show ∀ᵐ p ∂(volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)),
    (Metric.closedBall (0 : ℝ × ℝ) R).indicator f (flip p) = f (p.1, -p.2)
  rw [ae_restrict_iff' measurableSet_closedBall]
  refine ae_of_all _ fun p hp => ?_
  have hmem : flip p ∈ Metric.closedBall (0 : ℝ × ℝ) R := by
    simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, flip] at hp ⊢
    simpa using hp
  rw [Set.indicator_of_mem hmem]
  rfl

lemma weakGrad_eq_neg_dzUpper_flip_ae {d k h α : ℝ} (hd : 0 < d) (hk : 0 < k)
    {u : ℝ × ℝ → ℂ} {g : ℝ × ℝ → Fin 2 → ℂ} {c : ℂ} {a : ℤ → ℂ}
    (hg : ∀ i R, MemLp (fun p => g p i) 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)))
    (hwg : ∀ (i : Fin 2) (φ : ℝ × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ p, u p * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ) = -∫ p, g p i * ((φ p : ℝ) : ℂ))
    (hdn : ∀ x z : ℝ, z < -h →
      HasSum (fun m : ℤ => a m * downMode d k α m (x, z))
        (u (x, z) - c * upMode d k α 0 (x, z)))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKL : K ⊆ {p : ℝ × ℝ | p.2 < -(|h| + 1 + 1 / 2)}) :
    ∀ᵐ p ∂(volume.restrict K), g p 1 = -dzUpper d k α c a (p.1, -p.2) := by
  let flip : ℝ × ℝ ≃ₜ ℝ × ℝ := (Homeomorph.refl ℝ).prodCongr (Homeomorph.neg ℝ)
  have hflip : ∀ p : ℝ × ℝ, flip p = (p.1, -p.2) := fun _ => rfl
  have hmp : MeasurePreserving flip volume volume :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  let uf : ℝ × ℝ → ℂ := fun p => u (p.1, -p.2)
  let gf : ℝ × ℝ → Fin 2 → ℂ := fun p i => if i = 1 then -g (p.1, -p.2) 1 else g (p.1, -p.2) 0
  have hgf_mem : ∀ i R, MemLp (fun p => gf p i) 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)) := by
    intro i R
    fin_cases i
    · simpa [gf] using memLp_flip_z (hg 0) R
    · have heq : (fun p : ℝ × ℝ => gf p 1) = -(fun p : ℝ × ℝ => g (p.1, -p.2) 1) := by
        ext p; simp [gf]
      change MemLp (fun p : ℝ × ℝ => gf p 1) 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R))
      rw [heq]
      exact (memLp_flip_z (hg 1) R).neg
  have hupf : ∀ x z : ℝ, h < z →
      HasSum (fun m : ℤ => a m * upMode d k α m (x, z))
        (uf (x, z) - c * downMode d k α 0 (x, z)) := by
    intro x z hz
    have h1 := hdn x (-z) (by linarith)
    simpa [uf, downMode_flip, upMode_flip] using h1
  have hKf : IsCompact (flip '' K) := hK.image flip.continuous
  have hKfU : flip '' K ⊆ {p : ℝ × ℝ | |h| + 1 + 1 / 2 < p.2} := by
    rintro _ ⟨p, hp, rfl⟩
    have hlt : p.2 < -(|h| + 1 + 1 / 2) := hKL hp
    rw [hflip]
    change |h| + 1 + 1 / 2 < -p.2
    linarith
  have hwgf : ∀ (i : Fin 2) (φ : ℝ × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ p, uf p * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ) = -∫ p, gf p i * ((φ p : ℝ) : ℂ) := by
    intro i φ hφ_cd hφ_cs
    fin_cases i
    · simp only [gf, Fin.zero_eta, Fin.isValue, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte]
      let φf : ℝ × ℝ → ℝ := fun p => φ (p.1, -p.2)
      have hφf_cd : ContDiff ℝ (⊤ : ℕ∞) φf := hφ_cd.comp (contDiff_fst.prodMk contDiff_snd.neg)
      have hφf_cs : HasCompactSupport φf := hφ_cs.comp_homeomorph flip
      have hφf_fd : ∀ p : ℝ × ℝ, fderiv ℝ φf p (coordDir 0) = fderiv ℝ φ (p.1, -p.2) (coordDir 0) := by
        intro p
        have h1 : HasFDerivAt φ (fderiv ℝ φ (p.1, -p.2)) (p.1, -p.2) :=
          (hφ_cd.differentiable (by simp) _).hasFDerivAt
        have h2 : HasFDerivAt (fun q : ℝ × ℝ => (q.1, -q.2))
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))) p :=
          hasFDerivAt_fst.prodMk hasFDerivAt_snd.neg
        have h3 : HasFDerivAt φf ((fderiv ℝ φ (p.1, -p.2)).comp
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ)))) p :=
          h1.comp p h2
        rw [h3.fderiv]
        have hdir : ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))) (coordDir 0) =
            coordDir 0 := by simp [coordDir]
        rw [ContinuousLinearMap.comp_apply, hdir]
      have hchg1 : ∫ p : ℝ × ℝ, uf p * ((fderiv ℝ φ p (coordDir 0) : ℝ) : ℂ) =
          ∫ p : ℝ × ℝ, u p * ((fderiv ℝ φf p (coordDir 0) : ℝ) : ℂ) := by
        have h := hmp.integral_comp flip.measurableEmbedding
          (fun p : ℝ × ℝ => u p * ((fderiv ℝ φf p (coordDir 0) : ℝ) : ℂ))
        simpa [hflip, uf, hφf_fd] using h
      have hchg2 : ∫ p : ℝ × ℝ, g (p.1, -p.2) 0 * ((φ p : ℝ) : ℂ) =
          ∫ p : ℝ × ℝ, g p 0 * ((φf p : ℝ) : ℂ) := by
        have h := hmp.integral_comp flip.measurableEmbedding
          (fun p : ℝ × ℝ => g p 0 * ((φf p : ℝ) : ℂ))
        simpa [hflip, φf] using h
      rw [hchg1, hchg2]
      exact hwg 0 φf hφf_cd hφf_cs
    · simpa [uf, gf] using weakGrad_flip_z hwg φ hφ_cd hφ_cs
  have hae := weakGrad_eq_dzUpper_ae hd hk hgf_mem hwgf hupf hKf hKfU
  rw [ae_restrict_iff' hKf.measurableSet] at hae
  have hae_comp := hmp.quasiMeasurePreserving.ae hae
  rw [ae_restrict_iff' hK.measurableSet]
  filter_upwards [hae_comp] with p hp hmem
  have h1 := hp ⟨p, hmem, rfl⟩
  rw [hflip] at h1
  simp only [gf, neg_neg, ↓reduceIte] at h1
  exact neg_eq_iff_eq_neg.mp h1

end RayleighWronskianProof

open MeasureTheory Matrix Arxivphysics_0610143 RayleighWronskianProof

theorem solution (d k h α : ℝ) (hd : 0 < d) (hk : 0 < k) (hα : |α| < k)
    (ε μ : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℂ) (hm : IsReciprocalGratingMedium d h ε μ)
    (u₁ u₂ : ℝ × ℝ → ℂ) (c₁p c₁m c₂p c₂m : ℂ) (a₁p a₁m a₂p a₂m : ℤ → ℂ)
    (hw₁ : IsWeakSolution (tmCoeff ε) (tmPot μ) k u₁)
    (hq₁ : IsQuasiPeriodic d α u₁)
    (hup₁ : ∀ x z : ℝ, h < z →
      HasSum (fun m : ℤ => a₁p m * upMode d k α m (x, z))
        (u₁ (x, z) - c₁p * downMode d k α 0 (x, z)))
    (hdn₁ : ∀ x z : ℝ, z < -h →
      HasSum (fun m : ℤ => a₁m m * downMode d k α m (x, z))
        (u₁ (x, z) - c₁m * upMode d k α 0 (x, z)))
    (hw₂ : IsWeakSolution (tmCoeff ε) (tmPot μ) k u₂)
    (hq₂ : IsQuasiPeriodic d (-α) u₂)
    (hup₂ : ∀ x z : ℝ, h < z →
      HasSum (fun m : ℤ => a₂p m * upMode d k (-α) m (x, z))
        (u₂ (x, z) - c₂p * downMode d k (-α) 0 (x, z)))
    (hdn₂ : ∀ x z : ℝ, z < -h →
      HasSum (fun m : ℤ => a₂m m * downMode d k (-α) m (x, z))
        (u₂ (x, z) - c₂m * upMode d k (-α) 0 (x, z))) :
    c₁p * a₂p 0 + c₁m * a₂m 0 = c₂p * a₁p 0 + c₂m * a₁m 0 := by
  rcases hw₁ with ⟨hu₁, g₁, hg₁, hwg₁, hpde₁⟩
  rcases hw₂ with ⟨hu₂, g₂, hg₂, hwg₂, hpde₂⟩
  have hcut := weak_vacuum_flux_balance d k h α hd ε μ hm u₁ u₂ g₁ g₂
    hu₁ hg₁ hwg₁ hpde₁ hq₁ hu₂ hg₂ hwg₂ hpde₂ hq₂
  set Z : ℝ := |h| + 2
  change ∫ p : ℝ × ℝ, (u₁ p * g₂ p 1 - u₂ p * g₁ p 1) * ((chi d p.1 * deriv (psiMinus Z) p.2 : ℝ) : ℂ) =
    ∫ p : ℝ × ℝ, (u₁ p * g₂ p 1 - u₂ p * g₁ p 1) * ((chi d p.1 * deriv (psiPlus Z) p.2 : ℝ) : ℂ) at hcut
  set Kplus : Set (ℝ × ℝ) := Set.Icc 0 (2 * d) ×ˢ Set.Icc Z (Z + 1)
  set Kminus : Set (ℝ × ℝ) := Set.Icc 0 (2 * d) ×ˢ Set.Icc (-(Z + 1)) (-Z)
  have hKp_comp : IsCompact Kplus := isCompact_Icc.prod isCompact_Icc
  have hKm_comp : IsCompact Kminus := isCompact_Icc.prod isCompact_Icc
  have hKp_sub : Kplus ⊆ {p : ℝ × ℝ | |h| + 1 + 1 / 2 < p.2} := fun p hp => by
    have : Z ≤ p.2 := hp.2.1; change |h| + 1 + 1 / 2 < p.2; linarith
  have hKm_sub : Kminus ⊆ {p : ℝ × ℝ | p.2 < -(|h| + 1 + 1 / 2)} := fun p hp => by
    have : p.2 ≤ -Z := hp.2.2; change p.2 < -(|h| + 1 + 1 / 2); linarith
  obtain ⟨hcu₁, hcdz₁, _, hqdz₁⟩ := rayleigh_upper_regularity hd hk hup₁
  obtain ⟨hcu₂, hcdz₂, _, hqdz₂⟩ := rayleigh_upper_regularity hd hk hup₂
  have hup₁f : ∀ x z : ℝ, h < z → HasSum (fun m : ℤ => a₁m m * upMode d k α m (x, z))
      (u₁ (x, -z) - c₁m * downMode d k α 0 (x, z)) := fun x z hz => by
    simpa [downMode_flip, upMode_flip] using hdn₁ x (-z) (by linarith)
  have hup₂f : ∀ x z : ℝ, h < z → HasSum (fun m : ℤ => a₂m m * upMode d k (-α) m (x, z))
      (u₂ (x, -z) - c₂m * downMode d k (-α) 0 (x, z)) := fun x z hz => by
    simpa [downMode_flip, upMode_flip] using hdn₂ x (-z) (by linarith)
  obtain ⟨hcu₁f, hcdz₁f, _, hqdz₁f⟩ :=
    rayleigh_upper_regularity (u := fun p : ℝ × ℝ => u₁ (p.1, -p.2)) hd hk hup₁f
  obtain ⟨hcu₂f, hcdz₂f, _, hqdz₂f⟩ :=
    rayleigh_upper_regularity (u := fun p : ℝ × ℝ => u₂ (p.1, -p.2)) hd hk hup₂f
  have hg1p := weakGrad_eq_dzUpper_ae hd hk hg₁ hwg₁ hup₁ hKp_comp hKp_sub
  have hg2p := weakGrad_eq_dzUpper_ae hd hk hg₂ hwg₂ hup₂ hKp_comp hKp_sub
  have hg1m := weakGrad_eq_neg_dzUpper_flip_ae hd hk hg₁ hwg₁ hdn₁ hKm_comp hKm_sub
  have hg2m := weakGrad_eq_neg_dzUpper_flip_ae hd hk hg₂ hwg₂ hdn₂ hKm_comp hKm_sub
  rw [ae_restrict_iff' hKp_comp.measurableSet] at hg1p hg2p
  rw [ae_restrict_iff' hKm_comp.measurableSet] at hg1m hg2m
  have hexp1 : Complex.exp (Complex.I * (α : ℂ) * (d : ℂ)) *
      Complex.exp (Complex.I * ((-α : ℝ) : ℂ) * (d : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have : Complex.I * (α : ℂ) * (d : ℂ) + Complex.I * ((-α : ℝ) : ℂ) * (d : ℂ) = 0 := by
      push_cast; ring
    rw [this, Complex.exp_zero]
  have hRHS : ∫ p : ℝ × ℝ, (u₁ p * g₂ p 1 - u₂ p * g₁ p 1) *
        ((chi d p.1 * deriv (psiPlus Z) p.2 : ℝ) : ℂ) =
      2 * Complex.I * kzOf k α * (d : ℂ) * (c₁p * a₂p 0 - c₂p * a₁p 0) := by
    let Wp : ℝ × ℝ → ℂ := fun p =>
      (u₁ p * dzUpper d k (-α) c₂p a₂p p - u₂ p * dzUpper d k α c₁p a₁p p) *
        ((chi d p.1 * deriv (psiPlus Z) p.2 : ℝ) : ℂ)
    have hcongr : ∫ p : ℝ × ℝ, (u₁ p * g₂ p 1 - u₂ p * g₁ p 1) *
          ((chi d p.1 * deriv (psiPlus Z) p.2 : ℝ) : ℂ) = ∫ p, Wp p := by
      refine integral_congr_ae ?_
      filter_upwards [hg1p, hg2p] with p hp1 hp2
      by_cases hp : p ∈ Kplus
      · simp only [Wp, hp1 hp, hp2 hp]
      · simp only [Kplus, Set.mem_prod, not_and_or] at hp
        rcases hp with hx | hz
        · simp [Wp, chi_eq_zero_of_notMem_Icc hd hx]
        · simp [Wp, deriv_psiPlus_eq_zero_of_notMem_Icc hz]
    rw [hcongr]
    have hWp_cont : Continuous Wp := by
      rw [continuous_iff_continuousAt]
      intro p
      by_cases hz : |h| + 1 + 1 / 2 < p.2
      · have hopen : {q : ℝ × ℝ | |h| + 1 + 1 / 2 < q.2} ∈ nhds p :=
          (isOpen_lt continuous_const continuous_snd).mem_nhds hz
        exact (((hcu₁.continuousAt hopen).mul (hcdz₂.continuousAt hopen)).sub
          ((hcu₂.continuousAt hopen).mul (hcdz₁.continuousAt hopen))).mul
          (Complex.continuous_ofReal.comp
            (((contDiff_chi d).continuous.comp continuous_fst).mul
              (((contDiff_psiPlus Z).continuous_deriv (by simp)).comp continuous_snd))).continuousAt
      · have hlt : p.2 < Z := by linarith
        have hopen : {q : ℝ × ℝ | q.2 < Z} ∈ nhds p :=
          (isOpen_lt continuous_snd continuous_const).mem_nhds hlt
        have hev : Wp =ᶠ[nhds p] 0 := by
          filter_upwards [hopen] with q hq
          have h0 : deriv (psiPlus Z) q.2 = 0 := deriv_psiPlus_eq_zero_of_notMem_Icc
            (fun hm => by linarith [hm.1, hq])
          simp [Wp, h0]
        exact continuousAt_const.congr hev.symm
    have hWp_cs : HasCompactSupport Wp :=
      HasCompactSupport.of_support_subset_isCompact hKp_comp fun p hp => by
        by_contra hnot
        simp only [Kplus, Set.mem_prod, not_and_or] at hnot
        rcases hnot with hx | hz
        · exact hp (by simp [Wp, chi_eq_zero_of_notMem_Icc hd hx])
        · exact hp (by simp [Wp, deriv_psiPlus_eq_zero_of_notMem_Icc hz])
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm Wp
      (by rw [← Measure.volume_eq_prod]; exact hWp_cont.integrable_of_hasCompactSupport hWp_cs)]
    have hinner : ∀ z : ℝ, ∫ x : ℝ, Wp (x, z) =
        ((deriv (psiPlus Z) z : ℝ) : ℂ) *
          (2 * Complex.I * kzOf k α * (d : ℂ) * (c₁p * a₂p 0 - c₂p * a₁p 0)) := by
      intro z
      by_cases hz : z ∈ Set.Icc Z (Z + 1)
      · have hz_gt : |h| + 1 + 1 / 2 < z := by linarith [hz.1]
        have hre : (fun x : ℝ => Wp (x, z)) = fun x =>
            ((deriv (psiPlus Z) z : ℝ) : ℂ) *
              ((u₁ (x, z) * dzUpper d k (-α) c₂p a₂p (x, z) -
                u₂ (x, z) * dzUpper d k α c₁p a₁p (x, z)) * (chi d x : ℂ)) := by
          ext x; simp only [Wp]; push_cast; ring
        rw [hre, integral_const_mul]
        congr 1
        have hf_cont : Continuous (fun x : ℝ => u₁ (x, z) * dzUpper d k (-α) c₂p a₂p (x, z) -
            u₂ (x, z) * dzUpper d k α c₁p a₁p (x, z)) := by
          have hsub : Set.MapsTo (fun x : ℝ => (x, z)) Set.univ {p : ℝ × ℝ | |h| + 1 + 1 / 2 < p.2} :=
            fun _ _ => hz_gt
          have hmap : Continuous (fun x : ℝ => (x, z)) := continuous_id.prodMk continuous_const
          rw [← continuousOn_univ]
          exact ((hcu₁.comp hmap.continuousOn hsub).mul (hcdz₂.comp hmap.continuousOn hsub)).sub
            ((hcu₂.comp hmap.continuousOn hsub).mul (hcdz₁.comp hmap.continuousOn hsub))
        have hf_per : ∀ x : ℝ,
            u₁ (x + d, z) * dzUpper d k (-α) c₂p a₂p (x + d, z) -
              u₂ (x + d, z) * dzUpper d k α c₁p a₁p (x + d, z) =
            u₁ (x, z) * dzUpper d k (-α) c₂p a₂p (x, z) -
              u₂ (x, z) * dzUpper d k α c₁p a₁p (x, z) := fun x => by
          rw [hq₁ x z, hq₂ x z, hqdz₁ x z hz_gt, hqdz₂ x z hz_gt]
          calc _ = (Complex.exp (Complex.I * (α : ℂ) * (d : ℂ)) *
                      Complex.exp (Complex.I * ((-α : ℝ) : ℂ) * (d : ℂ))) *
                    (u₁ (x, z) * dzUpper d k (-α) c₂p a₂p (x, z) -
                      u₂ (x, z) * dzUpper d k α c₁p a₁p (x, z)) := by ring
            _ = _ := by rw [hexp1, one_mul]
        rw [integral_periodic_mul_chi hd hf_cont hf_per]
        exact rayleigh_upper_wronskian hd hk hup₁ hup₂ hz_gt
      · simp [Wp, deriv_psiPlus_eq_zero_of_notMem_Icc hz]
    simp_rw [hinner, integral_mul_const]
    have h1 : ∫ z : ℝ, ((deriv (psiPlus Z) z : ℝ) : ℂ) = 1 := by
      have hint : Integrable (deriv (psiPlus Z)) volume :=
        ((contDiff_psiPlus Z).continuous_deriv (by simp)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun z hz =>
            by_contra fun hnot => hz (deriv_psiPlus_eq_zero_of_notMem_Icc hnot))
      have hcomp := Complex.ofRealCLM.integral_comp_comm hint
      simpa [Complex.ofRealCLM_apply, integral_deriv_psiPlus Z] using hcomp
    rw [h1, one_mul]
  have hLHS : ∫ p : ℝ × ℝ, (u₁ p * g₂ p 1 - u₂ p * g₁ p 1) *
        ((chi d p.1 * deriv (psiMinus Z) p.2 : ℝ) : ℂ) =
      -(2 * Complex.I * kzOf k α * (d : ℂ) * (c₁m * a₂m 0 - c₂m * a₁m 0)) := by
    let Wm : ℝ × ℝ → ℂ := fun p =>
      (-(u₁ p * dzUpper d k (-α) c₂m a₂m (p.1, -p.2) -
          u₂ p * dzUpper d k α c₁m a₁m (p.1, -p.2))) *
        ((chi d p.1 * deriv (psiMinus Z) p.2 : ℝ) : ℂ)
    have hcongr : ∫ p : ℝ × ℝ, (u₁ p * g₂ p 1 - u₂ p * g₁ p 1) *
          ((chi d p.1 * deriv (psiMinus Z) p.2 : ℝ) : ℂ) = ∫ p, Wm p := by
      refine integral_congr_ae ?_
      filter_upwards [hg1m, hg2m] with p hp1 hp2
      by_cases hp : p ∈ Kminus
      · simp only [Wm, hp1 hp, hp2 hp]; ring
      · simp only [Kminus, Set.mem_prod, not_and_or] at hp
        rcases hp with hx | hz
        · simp [Wm, chi_eq_zero_of_notMem_Icc hd hx]
        · simp [Wm, deriv_psiMinus_eq_zero_of_notMem_Icc hz]
    rw [hcongr]
    have hWm_cont : Continuous Wm := by
      rw [continuous_iff_continuousAt]
      intro p
      by_cases hz : p.2 < -(|h| + 1 + 1 / 2)
      · have hopen : {q : ℝ × ℝ | |h| + 1 + 1 / 2 < q.2} ∈ nhds (p.1, -p.2) :=
          (isOpen_lt continuous_const continuous_snd).mem_nhds (by dsimp; linarith)
        have hfl : Continuous (fun q : ℝ × ℝ => (q.1, -q.2)) :=
          continuous_fst.prodMk continuous_snd.neg
        have hu1a : ContinuousAt u₁ p := by
          have hcomp : ContinuousAt ((fun q : ℝ × ℝ => u₁ (q.1, -q.2)) ∘ (fun q : ℝ × ℝ => (q.1, -q.2))) p :=
            ContinuousAt.comp (g := fun q : ℝ × ℝ => u₁ (q.1, -q.2)) (f := fun q : ℝ × ℝ => (q.1, -q.2))
              (hcu₁f.continuousAt hopen) (hfl.continuousAt (x := p))
          simpa [Function.comp_def] using hcomp
        have hu2a : ContinuousAt u₂ p := by
          have hcomp : ContinuousAt ((fun q : ℝ × ℝ => u₂ (q.1, -q.2)) ∘ (fun q : ℝ × ℝ => (q.1, -q.2))) p :=
            ContinuousAt.comp (g := fun q : ℝ × ℝ => u₂ (q.1, -q.2)) (f := fun q : ℝ × ℝ => (q.1, -q.2))
              (hcu₂f.continuousAt hopen) (hfl.continuousAt (x := p))
          simpa [Function.comp_def] using hcomp
        have hdz1a : ContinuousAt (fun q : ℝ × ℝ => dzUpper d k α c₁m a₁m (q.1, -q.2)) p :=
          ContinuousAt.comp (g := dzUpper d k α c₁m a₁m) (f := fun q : ℝ × ℝ => (q.1, -q.2))
            (hcdz₁f.continuousAt hopen) (hfl.continuousAt (x := p))
        have hdz2a : ContinuousAt (fun q : ℝ × ℝ => dzUpper d k (-α) c₂m a₂m (q.1, -q.2)) p :=
          ContinuousAt.comp (g := dzUpper d k (-α) c₂m a₂m) (f := fun q : ℝ × ℝ => (q.1, -q.2))
            (hcdz₂f.continuousAt hopen) (hfl.continuousAt (x := p))
        exact (((hu1a.mul hdz2a).sub (hu2a.mul hdz1a)).neg).mul
          (Complex.continuous_ofReal.comp
            (((contDiff_chi d).continuous.comp continuous_fst).mul
              (((contDiff_psiMinus Z).continuous_deriv (by simp)).comp continuous_snd))).continuousAt
      · have hgt : -Z < p.2 := by linarith
        have hopen : {q : ℝ × ℝ | -Z < q.2} ∈ nhds p :=
          (isOpen_lt continuous_const continuous_snd).mem_nhds hgt
        have hev : Wm =ᶠ[nhds p] 0 := by
          filter_upwards [hopen] with q hq
          have h0 : deriv (psiMinus Z) q.2 = 0 := deriv_psiMinus_eq_zero_of_notMem_Icc
            (fun hm => by linarith [hm.2, hq])
          simp [Wm, h0]
        exact continuousAt_const.congr hev.symm
    have hWm_cs : HasCompactSupport Wm :=
      HasCompactSupport.of_support_subset_isCompact hKm_comp fun p hp => by
        by_contra hnot
        simp only [Kminus, Set.mem_prod, not_and_or] at hnot
        rcases hnot with hx | hz
        · exact hp (by simp [Wm, chi_eq_zero_of_notMem_Icc hd hx])
        · exact hp (by simp [Wm, deriv_psiMinus_eq_zero_of_notMem_Icc hz])
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm Wm
      (by rw [← Measure.volume_eq_prod]; exact hWm_cont.integrable_of_hasCompactSupport hWm_cs)]
    have hinner : ∀ z : ℝ, ∫ x : ℝ, Wm (x, z) =
        ((deriv (psiMinus Z) z : ℝ) : ℂ) *
          (-(2 * Complex.I * kzOf k α * (d : ℂ) * (c₁m * a₂m 0 - c₂m * a₁m 0))) := by
      intro z
      by_cases hz : z ∈ Set.Icc (-(Z + 1)) (-Z)
      · have hz_gt : |h| + 1 + 1 / 2 < -z := by linarith [hz.2]
        have hre : (fun x : ℝ => Wm (x, z)) = fun x =>
            (-((deriv (psiMinus Z) z : ℝ) : ℂ)) *
              ((u₁ (x, -(-z)) * dzUpper d k (-α) c₂m a₂m (x, -z) -
                u₂ (x, -(-z)) * dzUpper d k α c₁m a₁m (x, -z)) * (chi d x : ℂ)) := by
          ext x; simp only [Wm, neg_neg]; push_cast; ring
        rw [hre, integral_const_mul]
        have hf_cont : Continuous (fun x : ℝ => u₁ (x, -(-z)) * dzUpper d k (-α) c₂m a₂m (x, -z) -
            u₂ (x, -(-z)) * dzUpper d k α c₁m a₁m (x, -z)) := by
          have hsub : Set.MapsTo (fun x : ℝ => (x, -z)) Set.univ {p : ℝ × ℝ | |h| + 1 + 1 / 2 < p.2} :=
            fun _ _ => hz_gt
          have hmap : Continuous (fun x : ℝ => (x, -z)) := continuous_id.prodMk continuous_const
          rw [← continuousOn_univ]
          exact ((hcu₁f.comp hmap.continuousOn hsub).mul (hcdz₂f.comp hmap.continuousOn hsub)).sub
            ((hcu₂f.comp hmap.continuousOn hsub).mul (hcdz₁f.comp hmap.continuousOn hsub))
        have hf_per : ∀ x : ℝ,
            u₁ (x + d, -(-z)) * dzUpper d k (-α) c₂m a₂m (x + d, -z) -
              u₂ (x + d, -(-z)) * dzUpper d k α c₁m a₁m (x + d, -z) =
            u₁ (x, -(-z)) * dzUpper d k (-α) c₂m a₂m (x, -z) -
              u₂ (x, -(-z)) * dzUpper d k α c₁m a₁m (x, -z) := fun x => by
          rw [hq₁ x (-(-z)), hq₂ x (-(-z)), hqdz₁f x (-z) hz_gt, hqdz₂f x (-z) hz_gt]
          calc _ = (Complex.exp (Complex.I * (α : ℂ) * (d : ℂ)) *
                      Complex.exp (Complex.I * ((-α : ℝ) : ℂ) * (d : ℂ))) *
                    (u₁ (x, -(-z)) * dzUpper d k (-α) c₂m a₂m (x, -z) -
                      u₂ (x, -(-z)) * dzUpper d k α c₁m a₁m (x, -z)) := by ring
            _ = _ := by rw [hexp1, one_mul]
        rw [integral_periodic_mul_chi hd hf_cont hf_per,
          rayleigh_upper_wronskian (u₁ := fun p : ℝ × ℝ => u₁ (p.1, -p.2))
            (u₂ := fun p : ℝ × ℝ => u₂ (p.1, -p.2)) hd hk hup₁f hup₂f hz_gt]
        ring
      · simp [Wm, deriv_psiMinus_eq_zero_of_notMem_Icc hz]
    simp_rw [hinner, integral_mul_const]
    have h1 : ∫ z : ℝ, ((deriv (psiMinus Z) z : ℝ) : ℂ) = 1 := by
      have hint : Integrable (deriv (psiMinus Z)) volume :=
        ((contDiff_psiMinus Z).continuous_deriv (by simp)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun z hz =>
            by_contra fun hnot => hz (deriv_psiMinus_eq_zero_of_notMem_Icc hnot))
      have hcomp := Complex.ofRealCLM.integral_comp_comm hint
      simpa [Complex.ofRealCLM_apply, integral_deriv_psiMinus Z] using hcomp
    rw [h1, one_mul]
  rw [hLHS, hRHS] at hcut
  have hfac : (2 * Complex.I * kzOf k α * (d : ℂ)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (kzOf_alpha_ne_zero hk hα)) (Complex.ofReal_ne_zero.mpr hd.ne')
  have h0 : (2 * Complex.I * kzOf k α * (d : ℂ)) *
      ((c₁p * a₂p 0 + c₁m * a₂m 0) - (c₂p * a₁p 0 + c₂m * a₁m 0)) = 0 := by
    linear_combination -hcut
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hfac)
