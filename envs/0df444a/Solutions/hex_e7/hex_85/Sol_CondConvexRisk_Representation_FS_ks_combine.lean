-- Prove2me | solution 1 for CondConvexRisk.Representation.FS.ks_combine
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:40:02.721384+00:00
-- url     : https://prove2.me/submissions/c27d4c64-715f-45b1-bc19-8d60bb9f3945

import Mathlib

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

namespace CondConvexRisk.Representation.FS.AuxKSC

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

lemma inner_eq_integral (f g : Lp ℝ 2 P) : inner ℝ f g = ∫ ω, f ω * g ω ∂P := by
  rw [MeasureTheory.L2.inner_def]
  congr 1
  funext ω
  simp [mul_comm]

lemma integrable_of_L2 [IsProbabilityMeasure P] (f : Lp ℝ 2 P) : Integrable (fun ω => f ω) P :=
  (Lp.memLp f).integrable (by norm_num)

lemma abs_inner_le [IsProbabilityMeasure P] (f g : Lp ℝ 2 P) (R : ℝ) (hg : ∀ᵐ ω ∂P, |g ω| ≤ R) :
    |inner ℝ f g| ≤ R * ∫ ω, |f ω| ∂P := by
  rw [inner_eq_integral]
  calc |∫ ω, f ω * g ω ∂P| ≤ ∫ ω, |f ω * g ω| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, |f ω| * R ∂P := by
        apply integral_mono_of_nonneg
        · exact Eventually.of_forall fun ω => abs_nonneg _
        · exact (integrable_of_L2 f).abs.mul_const R
        · filter_upwards [hg] with ω hω
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left hω (abs_nonneg _)
    _ = R * ∫ ω, |f ω| ∂P := by rw [integral_mul_const, mul_comm]

/-- Indicator vectors in `ℕ →ᵇ ℝ`. -/
noncomputable def ev (s : Finset ℕ) : ℕ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun i => if i ∈ s then (1 : ℝ) else 0) 1 (by intro i; split_ifs <;> simp)

lemma ev_apply (s : Finset ℕ) (i : ℕ) : ev s i = if i ∈ s then (1 : ℝ) else 0 := rfl

lemma sum_smul_ev_apply (s : Finset ℕ) (b : ℕ → ℝ) (i : ℕ) :
    (∑ j ∈ s, b j • ev {j}) i = if i ∈ s then b i else 0 := by
  rw [BoundedContinuousFunction.coe_sum, Finset.sum_apply]
  simp only [BoundedContinuousFunction.coe_smul, ev_apply,
    Finset.mem_singleton, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]

end CondConvexRisk.Representation.FS.AuxKSC

open CondConvexRisk.Representation.FS.AuxKSC

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : Set (Lp ℝ 2 P)) (hS : Convex ℝ S) (hSb : ∀ g ∈ S, ∃ R : ℝ, ∀ᵐ ω ∂P, |g ω| ≤ R)
    (w : ℕ → Lp ℝ 2 P) (c : ℝ) (hw : ∀ j : ℕ, ((j : ℝ) + 1) * ∫ ω, |w j ω| ∂P ≤ c)
    (hcut : ∀ g ∈ S, ∃ j : ℕ, 1 < inner ℝ (w j) g) :
    ∃ z : Ω → ℝ, Integrable z P ∧ ∀ g ∈ S, 1 ≤ ∫ ω, z ω * g ω ∂P := by
  classical
  have hI0 : ∀ j, 0 ≤ ∫ ω, |w j ω| ∂P := fun j => integral_nonneg fun _ => abs_nonneg _
  have hc0 : 0 ≤ c := le_trans (mul_nonneg (by positivity) (hI0 0)) (hw 0)
  have hwj : ∀ j : ℕ, ∫ ω, |w j ω| ∂P ≤ c / ((j : ℝ) + 1) := by
    intro j
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact hw j
  have hwc : ∀ j : ℕ, ∫ ω, |w j ω| ∂P ≤ c := by
    intro j
    refine le_trans (hwj j) ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  -- the sets
  let Tset : Set (ℕ →ᵇ ℝ) := {t | ∃ g ∈ S, ∀ j, t j = inner ℝ (w j) g}
  let U : Set (ℕ →ᵇ ℝ) := {t | ∃ η > 0, ∀ j, t j ≤ 1 - η}
  have hTconv : Convex ℝ Tset := by
    rintro t1 ⟨g1, hg1, ht1⟩ t2 ⟨g2, hg2, ht2⟩ a b ha hb hab
    refine ⟨a • g1 + b • g2, hS hg1 hg2 ha hb hab, fun j => ?_⟩
    simp only [BoundedContinuousFunction.coe_add, BoundedContinuousFunction.coe_smul,
      Pi.add_apply, smul_eq_mul, ht1, ht2, inner_add_right, inner_smul_right]
  have hUconv : Convex ℝ U := by
    rintro t1 ⟨η1, hη1, ht1⟩ t2 ⟨η2, hη2, ht2⟩ a b ha hb hab
    refine ⟨min η1 η2, lt_min hη1 hη2, fun j => ?_⟩
    simp only [BoundedContinuousFunction.coe_add, BoundedContinuousFunction.coe_smul,
      Pi.add_apply, smul_eq_mul]
    have h1 : a * t1 j ≤ a * (1 - min η1 η2) :=
      mul_le_mul_of_nonneg_left (le_trans (ht1 j) (by linarith [min_le_left η1 η2])) ha
    have h2 : b * t2 j ≤ b * (1 - min η1 η2) :=
      mul_le_mul_of_nonneg_left (le_trans (ht2 j) (by linarith [min_le_right η1 η2])) hb
    have h3 : a * (1 - min η1 η2) + b * (1 - min η1 η2) = 1 - min η1 η2 := by
      rw [← add_mul, hab, one_mul]
    linarith
  have hUopen : IsOpen U := by
    rw [Metric.isOpen_iff]
    rintro t ⟨η, hη, ht⟩
    refine ⟨η / 2, by positivity, fun s hs => ⟨η / 2, by positivity, fun j => ?_⟩⟩
    have h1 := BoundedContinuousFunction.dist_coe_le_dist (f := s) (g := t) j
    rw [Metric.mem_ball] at hs
    rw [Real.dist_eq] at h1
    have := ht j
    have := (abs_le.1 (le_trans h1 hs.le)).2
    linarith
  have hdisj : Disjoint U Tset := by
    rw [Set.disjoint_left]
    rintro t ⟨η, hη, ht⟩ ⟨g, hg, htg⟩
    obtain ⟨j, hj⟩ := hcut g hg
    have := ht j
    rw [htg j] at this
    linarith
  obtain ⟨φ, u, hφU, hφT⟩ := geometric_hahn_banach_open hUconv hUopen hTconv hdisj
  have hu : 0 < u := by
    have := hφU 0 ⟨1, one_pos, fun j => by simp⟩
    simpa using this
  let a : ℕ → ℝ := fun j => φ (ev {j})
  have ha0 : ∀ j, 0 ≤ a j := by
    intro j
    by_contra hneg
    push Not at hneg
    have hmem : (-((u + 1) / (-a j))) • ev {j} ∈ U := by
      refine ⟨1, one_pos, fun i => ?_⟩
      have hpos : 0 < (u + 1) / (-a j) := div_pos (by linarith) (by linarith)
      simp only [BoundedContinuousFunction.coe_smul, smul_eq_mul, ev_apply]
      split_ifs <;> nlinarith
    have := hφU _ hmem
    rw [map_smul, smul_eq_mul] at this
    have hne : -a j ≠ 0 := by linarith
    have : -((u + 1) / -a j) * a j = u + 1 := by
      have h4 : -((u + 1) / -a j) * a j = (u + 1) / -a j * -a j := by ring
      rw [h4, div_mul_cancel₀ _ hne]
    linarith
  have hsum_le : ∀ s : Finset ℕ, ∑ j ∈ s, a j ≤ 2 * u := by
    intro s
    have hes : ev s = ∑ j ∈ s, (1 : ℝ) • ev {j} := by
      ext i
      rw [sum_smul_ev_apply, ev_apply]
    have hmem : (1 / 2 : ℝ) • ev s ∈ U := by
      refine ⟨1 / 2, by norm_num, fun i => ?_⟩
      simp only [BoundedContinuousFunction.coe_smul, smul_eq_mul, ev_apply]
      split_ifs <;> norm_num
    have h := hφU _ hmem
    rw [map_smul, smul_eq_mul, hes, map_sum] at h
    simp only [map_smul, smul_eq_mul, one_mul] at h
    linarith
  have ha_summ : Summable a := summable_of_sum_le (fun j => ha0 j) hsum_le
  -- the representation of `φ` on the image of `S`
  have hrep : ∀ g ∈ S, u ≤ ∑' j, a j * inner ℝ (w j) g := by
    intro g hg
    obtain ⟨R, hR⟩ := hSb g hg
    set R' := max R 0 with hR'def
    have hR' : ∀ᵐ ω ∂P, |g ω| ≤ R' := by
      filter_upwards [hR] with ω hω using le_trans hω (le_max_left _ _)
    have hR'0 : 0 ≤ R' := le_max_right _ _
    have hbd : ∀ j : ℕ, |inner ℝ (w j) g| ≤ R' * c / ((j : ℝ) + 1) := by
      intro j
      refine le_trans (abs_inner_le (w j) g R' hR') ?_
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hwj j) hR'0
    have hbd' : ∀ j : ℕ, |inner ℝ (w j) g| ≤ R' * c := by
      intro j
      refine le_trans (abs_inner_le (w j) g R' hR') ?_
      exact mul_le_mul_of_nonneg_left (hwc j) hR'0
    let t : ℕ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
      (fun j => inner ℝ (w j) g) (R' * c) (fun j => by rw [Real.norm_eq_abs]; exact hbd' j)
    have htT : t ∈ Tset := ⟨g, hg, fun j => rfl⟩
    have hu_le := hφT t htT
    let tr : ℕ → (ℕ →ᵇ ℝ) := fun N => ∑ j ∈ Finset.range N, inner ℝ (w j) g • ev {j}
    have htr_norm : ∀ N : ℕ, ‖tr N - t‖ ≤ R' * c * (1 / ((N : ℝ) + 1)) := by
      intro N
      rw [BoundedContinuousFunction.norm_le (by positivity)]
      intro i
      simp only [tr, BoundedContinuousFunction.coe_sub, Pi.sub_apply, sum_smul_ev_apply,
        Finset.mem_range]
      have hti : t i = inner ℝ (w i) g := rfl
      rw [hti]
      split_ifs with hi
      · simp; positivity
      · rw [zero_sub, norm_neg, Real.norm_eq_abs]
        refine le_trans (hbd i) ?_
        rw [mul_one_div]
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        push Not at hi
        have : (N : ℝ) ≤ i := by exact_mod_cast hi
        linarith
    have htr_lim : Tendsto tr atTop (𝓝 t) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h0 : Tendsto (fun N : ℕ => R' * c * (1 / ((N : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (R' * c)
      exact squeeze_zero (fun N => norm_nonneg _) htr_norm h0
    have hφlim : Tendsto (fun N => φ (tr N)) atTop (𝓝 (φ t)) :=
      (φ.continuous.tendsto t).comp htr_lim
    have hφtr : ∀ N, φ (tr N) = ∑ j ∈ Finset.range N, a j * inner ℝ (w j) g := by
      intro N
      simp only [tr, map_sum, map_smul, smul_eq_mul, a]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hsumm : Summable (fun j => a j * inner ℝ (w j) g) := by
      refine Summable.of_norm_bounded (g := fun j => a j * (R' * c)) (ha_summ.mul_right _) ?_
      intro j
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha0 j)]
      exact mul_le_mul_of_nonneg_left (hbd' j) (ha0 j)
    have hlim2 := hsumm.hasSum.tendsto_sum_nat
    have heq : φ t = ∑' j, a j * inner ℝ (w j) g := by
      refine tendsto_nhds_unique hφlim ?_
      simpa only [hφtr] using hlim2
    rw [← heq]; exact hu_le
  -- the density
  let G : Ω → ℝ := fun ω => ∑' j, a j * w j ω
  have hFint : ∀ j, Integrable (fun ω => a j * w j ω) P := fun j =>
    (integrable_of_L2 (w j)).const_mul (a j)
  have hFnorm : ∀ j, ∫ ω, ‖a j * w j ω‖ ∂P ≤ a j * c := by
    intro j
    have : ∫ ω, ‖a j * w j ω‖ ∂P = a j * ∫ ω, |w j ω| ∂P := by
      rw [← integral_const_mul]
      congr 1; funext ω
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha0 j)]
    rw [this]
    exact mul_le_mul_of_nonneg_left (hwc j) (ha0 j)
  have hlint_fin : ∑' j, ∫⁻ ω, ‖a j * w j ω‖ₑ ∂P ≠ ⊤ := by
    have h1 : ∀ j, ∫⁻ ω, ‖a j * w j ω‖ₑ ∂P ≤ ENNReal.ofReal (a j * c) := by
      intro j
      rw [← ofReal_integral_norm_eq_lintegral_enorm (hFint j)]
      exact ENNReal.ofReal_le_ofReal (hFnorm j)
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h1)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (ha0 j) hc0)
      (ha_summ.mul_right c)]
    exact ENNReal.ofReal_ne_top
  have hmeasF : ∀ j, AEMeasurable (fun ω => ‖a j * w j ω‖ₑ) P := fun j =>
    (hFint j).aestronglyMeasurable.enorm
  have hG_lint : ∫⁻ ω, ∑' j, ‖a j * w j ω‖ₑ ∂P ≠ ⊤ := by
    rw [lintegral_tsum hmeasF]; exact hlint_fin
  have hG_ae_summ : ∀ᵐ ω ∂P, Summable (fun j => a j * w j ω) := by
    have hlt := ae_lt_top' (AEMeasurable.tsum hmeasF) hG_lint
    filter_upwards [hlt] with ω hω
    refine Summable.of_nnnorm ?_
    rw [← ENNReal.tsum_coe_ne_top_iff_summable]
    exact hω.ne
  have hG_meas : AEStronglyMeasurable G P := by
    refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun N ω => ∑ j ∈ Finset.range N, a j * w j ω) (fun N => ?_) ?_
    · exact Finset.aestronglyMeasurable_fun_sum _ fun j _ => (hFint j).aestronglyMeasurable
    · filter_upwards [hG_ae_summ] with ω hω
      exact hω.hasSum.tendsto_sum_nat
  have hG_int : Integrable G P := by
    refine ⟨hG_meas, ?_⟩
    unfold HasFiniteIntegral
    refine lt_of_le_of_lt (lintegral_mono fun ω => enorm_tsum_le_tsum_enorm) ?_
    exact lt_top_iff_ne_top.2 hG_lint
  refine ⟨fun ω => u⁻¹ * G ω, hG_int.const_mul _, fun g hg => ?_⟩
  obtain ⟨R, hR⟩ := hSb g hg
  set R' := max R 0
  have hR' : ∀ᵐ ω ∂P, |g ω| ≤ R' := by
    filter_upwards [hR] with ω hω using le_trans hω (le_max_left _ _)
  have hR'0 : 0 ≤ R' := le_max_right _ _
  have hHint : ∀ j, Integrable (fun ω => a j * w j ω * g ω) P := by
    intro j
    refine Integrable.mono' ((hFint j).norm.mul_const R') ?_ ?_
    · exact (hFint j).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
    · filter_upwards [hR'] with ω hω
      rw [norm_mul, Real.norm_eq_abs (g ω)]
      exact mul_le_mul_of_nonneg_left hω (norm_nonneg _)
  have hHsumm : Summable (fun j => ∫ ω, ‖a j * w j ω * g ω‖ ∂P) := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun _ => norm_nonneg _)
      (fun j => ?_) ((ha_summ.mul_right c).mul_right R')
    calc ∫ ω, ‖a j * w j ω * g ω‖ ∂P ≤ ∫ ω, ‖a j * w j ω‖ * R' ∂P := by
          apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            ((hFint j).norm.mul_const R')
          filter_upwards [hR'] with ω hω
          rw [norm_mul, Real.norm_eq_abs (g ω)]
          exact mul_le_mul_of_nonneg_left hω (norm_nonneg _)
      _ = (∫ ω, ‖a j * w j ω‖ ∂P) * R' := integral_mul_const _ _
      _ ≤ a j * c * R' := mul_le_mul_of_nonneg_right (hFnorm j) hR'0
  have hswap := integral_tsum_of_summable_integral_norm hHint hHsumm
  have hterm : ∀ j, ∫ ω, a j * w j ω * g ω ∂P = a j * inner ℝ (w j) g := by
    intro j
    rw [inner_eq_integral, ← integral_const_mul]
    congr 1; funext ω; ring
  have hmain : ∫ ω, G ω * g ω ∂P = ∑' j, a j * inner ℝ (w j) g := by
    have : (fun ω => G ω * g ω) = fun ω => ∑' j, a j * w j ω * g ω := by
      funext ω; simp only [G]; rw [tsum_mul_right]
    rw [this, ← hswap]
    exact tsum_congr hterm
  have hcalc : ∫ ω, u⁻¹ * G ω * g ω ∂P = u⁻¹ * ∑' j, a j * inner ℝ (w j) g := by
    rw [← hmain, ← integral_const_mul]
    congr 1; funext ω; ring
  rw [hcalc]
  have := hrep g hg
  rw [le_inv_mul_iff₀ hu]
  linarith
