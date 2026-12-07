-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.strict_occupation_inverse_at_flat_or_infinite_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T08:20:25.434513+00:00
-- url     : https://prove2.me/submissions/9153a77a-7d17-4cf7-9ca3-57e94792b19e

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Theorems.hex_d7.hex_6b.Thm_Kyprianou_Ch10_LampertiRepair_occupation_strict_level_detected_at_earlier_physical_time
import Theorems.hex_0d.hex_e6.Thm_Kyprianou_Ch10_LampertiRepair_occupation_clock_remains_in_budget_at_or_before_inverse

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem solution
    {Ω : Type*} (Y : Time → Ω → Mass) (w : Ω) (b : Time) (a : Time)
    (hRight : ∀ t < b, ContinuousWithinAt (Clock.occupation Y w) (Ici t) t)
    :
    let A := Clock.occupation Y w
    let θ := Clock.inverse A (a : Mass)
    ((a : Mass) < A b → θ < (b : Mass) ∧ A θ.toNNReal = (a : Mass)) ∧
    (A b ≤ (a : Mass) →
      ((∀ t ≥ b, A t = A b) → θ = ⊤) ∧
      ((∀ t > b, A t = ⊤) → θ = (b : Mass))) := by
  let A := Clock.occupation Y w
  let θ := Clock.inverse A (a : Mass)
  have hc : Monotone A := by
    intro s t hst
    exact lintegral_mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hst))
  refine ⟨?_,?_⟩
  · intro h
    obtain ⟨s,hs,hsu⟩ := Kyprianou.Ch10.LampertiRepair.occupation_strict_level_detected_at_earlier_physical_time Y w a b h
    have Hs : θ ≤ (s : Mass) :=
      sInf_le (show (s : Mass) ∈ {v : Mass | v ≠ ⊤ ∧ (a : Mass) < A v.toNNReal} from
        ⟨ENNReal.coe_ne_top,by simpa only [ENNReal.toNNReal_coe] using hsu⟩)
    have hθ : θ < (b : Mass) := Hs.trans_lt (ENNReal.coe_lt_coe.mpr hs)
    have ht : θ ≠ ⊤ := ne_top_of_lt hθ
    have hCo : (θ.toNNReal : Mass) = θ := ENNReal.coe_toNNReal ht
    have hsB : θ.toNNReal < b := ENNReal.coe_lt_coe.mp (hCo.symm ▸ hθ)
    refine ⟨hθ,le_antisymm (Kyprianou.Ch10.LampertiRepair.occupation_clock_remains_in_budget_at_or_before_inverse Y w _ _ hCo.le) ?_⟩
    by_contra! hA
    have hn : {t : Time | A t < (a : Mass)} ∈ 𝓝[≥] θ.toNNReal :=
      (hRight θ.toNNReal hsB).tendsto (Iio_mem_nhds hA)
    obtain ⟨r,hr,hB⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hn
    obtain ⟨v,hv,hv'⟩ := sInf_lt_iff.mp
      (show θ < (r : Mass) from by rw [← hCo]; exact ENNReal.coe_lt_coe.mpr hr)
    have hvC := ENNReal.coe_toNNReal hv.1
    have hLow : θ.toNNReal ≤ v.toNNReal := ENNReal.coe_le_coe.mp (by rw [hCo,hvC]; exact sInf_le hv)
    have hUp : v.toNNReal < r := ENNReal.coe_lt_coe.mp (hvC.symm ▸ hv')
    exact (hB ⟨hLow,hUp⟩).not_ge hv.2.le
  · intro h
    have hBefore : (b : Mass) ≤ θ := by
      apply le_sInf
      intro v hv
      by_contra! hV
      have hvC := ENNReal.coe_toNNReal hv.1
      have hVB : v.toNNReal ≤ b := ENNReal.coe_le_coe.mp (hvC.symm ▸ hV.le)
      exact hv.2.not_ge ((hc hVB).trans h)
    constructor
    · intro hFlat
      have hEmpty : {v : Mass | v ≠ ⊤ ∧ (a : Mass) < A v.toNNReal} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro v hv
        by_cases H : v.toNNReal ≤ b
        · exact hv.2.not_ge ((hc H).trans h)
        · exact hv.2.not_ge ((hFlat _ (le_of_not_ge H)).trans_le h)
      change sInf {v : Mass | v ≠ ⊤ ∧ (a : Mass) < A v.toNNReal} = ⊤
      rw [hEmpty,sInf_empty]
    · intro hBlow
      refine le_antisymm ?_ hBefore
      apply le_of_forall_gt_imp_ge_of_dense
      intro v hv
      obtain ⟨r,hr,hrv⟩ := exists_between hv
      have hrTop : r ≠ ⊤ := ne_top_of_lt hrv
      have hrCo := ENNReal.coe_toNNReal hrTop
      have hrB : b < r.toNNReal := ENNReal.coe_lt_coe.mp (hrCo.symm ▸ hr)
      have hrA : (a : Mass) < A r.toNNReal := by
        change (a : Mass) < Clock.occupation Y w r.toNNReal
        rw [hBlow _ hrB]
        exact ENNReal.coe_lt_top
      exact (sInf_le (show r ∈ {v : Mass | v ≠ ⊤ ∧ (a : Mass) < A v.toNNReal} from
        ⟨hrTop,hrA⟩)).trans hrv.le
