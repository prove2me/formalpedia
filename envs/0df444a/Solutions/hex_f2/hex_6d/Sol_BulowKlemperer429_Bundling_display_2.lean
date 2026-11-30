-- Prove2me | solution 1 for BulowKlemperer429.Bundling.display_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:16:36.550349+00:00
-- url     : https://prove2.me/submissions/c90952ad-0aed-4fe4-b9f8-fe05474012e0

import Mathlib
import Definitions.hex_10.hex_d1.Def_BulowKlemperer429_Bundling_Revenue
open MeasureTheory Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false
namespace BK_D2
open BulowKlemperer429.Bundling
theorem exists_bound (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] {q : ℝ} (hq : 0 < q) :
    ∃ n : ℕ, ν {x : ℝ≥0 | (n : ℝ) ≤ (x : ℝ)} < ENNReal.ofReal q := by
  have hT := tendsto_measure_iInter_atTop (μ := ν) (s := fun n : ℕ => {x : ℝ≥0 | (n : ℝ) ≤ (x : ℝ)})
    (fun i => (measurableSet_le measurable_const measurable_subtype_coe).nullMeasurableSet)
    (by intro i j hij x hx; simp only [Set.mem_ofPred_eq] at *; exact le_trans (by exact_mod_cast hij) hx) ⟨0, measure_ne_top _ _⟩
  have hempty : (⋂ n : ℕ, {x : ℝ≥0 | (n : ℝ) ≤ (x : ℝ)}) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall,
      not_le]
    obtain ⟨n, hn⟩ := exists_nat_gt (x : ℝ)
    exact ⟨n, hn⟩
  rw [hempty, measure_empty] at hT
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal q := ENNReal.ofReal_pos.2 hq
  have := (hT.eventually (gt_mem_nhds hpos)).exists
  exact this
theorem bdd (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] {q : ℝ} (hq : 0 < q) :
    BddAbove {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal q ≤ ν {x | t ≤ (x : ℝ)}} := by
  obtain ⟨n, hn⟩ := exists_bound ν hq
  refine ⟨n, fun t ht => ?_⟩
  by_contra h
  push Not at h
  have : ν {x : ℝ≥0 | t ≤ (x : ℝ)} ≤ ν {x : ℝ≥0 | (n : ℝ) ≤ (x : ℝ)} :=
    measure_mono fun x hx => le_trans h.le hx
  exact absurd (ht.2.trans this) (not_le.2 hn)
theorem zero_mem (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] {q : ℝ} (hq : q ≤ 1) :
    (0 : ℝ) ∈ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal q ≤ ν {x | t ≤ (x : ℝ)}} := by
  refine ⟨le_rfl, ?_⟩
  have : {x : ℝ≥0 | (0 : ℝ) ≤ (x : ℝ)} = Set.univ := by
    ext x; simp
  rw [this, measure_univ]
  exact ENNReal.ofReal_le_one.2 hq
theorem nonneg (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    0 ≤ tailQuantile ν q :=
  le_csSup (bdd ν hq0) (zero_mem ν hq1)
theorem anti (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] :
    AntitoneOn (tailQuantile ν) (Set.Ioo 0 1) := by
  intro a ha b hb hab
  unfold tailQuantile
  apply csSup_le_csSup (bdd ν ha.1) ⟨0, zero_mem ν hb.2.le⟩
  intro t ht
  exact ⟨ht.1, le_trans (ENNReal.ofReal_le_ofReal hab) ht.2⟩
end BK_D2
open BulowKlemperer429.Bundling in
theorem solution (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (hreg : IsRegular ν) :
    ∀ᵐ q : ℝ ∂(volume.restrict (Set.Ioo 0 1)),
      DifferentiableAt ℝ (tailQuantile ν) q ∧
      q * (1 - q) * (-deriv (tailQuantile ν) q) ≤ tailQuantile ν q := by
  have hmono : MonotoneOn (fun q => -tailQuantile ν q) (Set.Ioo 0 1) := by
    intro a ha b hb hab
    exact neg_le_neg (BK_D2.anti ν ha hb hab)
  have hae := hmono.ae_differentiableWithinAt measurableSet_Ioo
  have hmem : ∀ᵐ q : ℝ ∂(volume.restrict (Set.Ioo 0 1)), q ∈ Set.Ioo (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioo
  filter_upwards [hae, hmem] with q hd hq
  have hd' : DifferentiableAt ℝ (fun q => -tailQuantile ν q) q :=
    hd.differentiableAt (isOpen_Ioo.mem_nhds hq)
  have hdv : DifferentiableAt ℝ (tailQuantile ν) q := by
    have := hd'.neg
    simpa using this
  refine ⟨hdv, ?_⟩
  set v := tailQuantile ν q with hvdef
  set v' := deriv (tailQuantile ν) q
  have hR : HasDerivAt (revenueCurve ν) (1 * v + q * v') q := by
    show HasDerivAt (fun x : ℝ => x * tailQuantile ν x) (1 * v + q * v') q
    exact HasDerivAt.mul (c := fun x : ℝ => x) (hasDerivAt_id' q) hdv.hasDerivAt
  have key : ∀ q' ∈ Set.Ioo q 1, -(q * v) ≤ (1 * v + q * v') * (q' - q) := by
    intro q' hq'
    have hq'mem : q' ∈ Set.Ioo (0 : ℝ) 1 := ⟨hq.1.trans hq'.1, hq'.2⟩
    have hs := hreg.slope_le_of_hasDerivAt hq hq'mem hq'.1 hR
    rw [slope_def_field] at hs
    have hpos : 0 < q' - q := sub_pos.2 hq'.1
    rw [div_le_iff₀ hpos] at hs
    have hR' : 0 ≤ revenueCurve ν q' :=
      mul_nonneg hq'mem.1.le (BK_D2.nonneg ν hq'mem.1 hq'mem.2.le)
    have : revenueCurve ν q = q * v := rfl
    linarith
  have hlim : Tendsto (fun q' : ℝ => (1 * v + q * v') * (q' - q)) (𝓝[<] 1)
      (𝓝 ((1 * v + q * v') * (1 - q))) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    exact ((continuous_const.mul (continuous_id.sub continuous_const)).tendsto 1)
  have hev : ∀ᶠ q' in 𝓝[<] (1 : ℝ), -(q * v) ≤ (1 * v + q * v') * (q' - q) := by
    have : Set.Ioo q 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT hq.2
    filter_upwards [this] with q' hq'
    exact key q' hq'
  have h := ge_of_tendsto hlim hev
  nlinarith [h]
