-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.strict_negative_is_stopping_in_original_right_history
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:49:31.869823+00:00
-- url     : https://prove2.me/submissions/c7eefd4f-5aae-42bf-877d-3bbc3294fb1b

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (F : Filtration Time m)
    (hF : ∀ s t : Time, s ≤ t → Measurable[F t] (X.path s)) :
    IsStoppingTime F.rightCont (Levy.firstStrictNegative X.path) := by
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro r
  change MeasurableSet[F.rightCont r] {w | Levy.firstStrictNegative X.path w < (r : Mass)}
  let J := {q : ℚ // Real.toNNReal (q : ℝ) < r}
  let E (q : J) := {w : Ω | X.path (Real.toNNReal (q.1 : ℝ)) w < 0}
  have he : {w | Levy.firstStrictNegative X.path w < (r : Mass)} = ⋃ q, E q := by
    ext w
    constructor
    · intro hw
      change sInf {t : Mass | t ≠ ⊤ ∧ X.path t.toNNReal w < 0} < (r : Mass) at hw
      obtain ⟨t,⟨ht,hNeg⟩,htr⟩ := sInf_lt_iff.mp hw
      have htr' : t.toNNReal < r := by
        rwa [← ENNReal.coe_lt_coe,ENNReal.coe_toNNReal ht]
      have hE : ∀ᶠ s in 𝓝[≥] t.toNNReal, X.path s w < 0 :=
        (hX.1 w t.toNNReal).eventually_lt_const hNeg
      obtain ⟨U,hUo,hUs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hE
      have hU : U ∩ Iio r ∈ 𝓝 t.toNNReal := inter_mem hUo (gt_mem_nhds htr')
      obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hU
      obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn
        (show (t.toNNReal : ℝ) < (t.toNNReal : ℝ) + ε by linarith)
      have hq0 : 0 ≤ (q : ℝ) := t.toNNReal.coe_nonneg.trans hq₁.le
      let v := Real.toNNReal (q : ℝ)
      have hv : (v : ℝ) = (q : ℝ) := Real.coe_toNNReal _ hq0
      have hvT : t.toNNReal ≤ v := by
        change (t.toNNReal : ℝ) ≤ (v : ℝ)
        rw [hv]
        exact hq₁.le
      have hvBall : v ∈ Metric.ball t.toNNReal ε := by
        change dist (v : ℝ) (t.toNNReal : ℝ) < ε
        rw [Real.dist_eq,hv,abs_of_nonneg (sub_nonneg.mpr hq₁.le)]
        linarith
      exact mem_iUnion.mpr ⟨⟨q,(hball hvBall).2⟩,hUs ⟨(hball hvBall).1,hvT⟩⟩
    · intro hw
      obtain ⟨q,hq⟩ := mem_iUnion.mp hw
      change sInf {t : Mass | t ≠ ⊤ ∧ X.path t.toNNReal w < 0} < (r : Mass)
      refine sInf_lt_iff.mpr ⟨(Real.toNNReal (q.1 : ℝ) : Mass),⟨ENNReal.coe_ne_top,?_⟩,
        ENNReal.coe_lt_coe.mpr q.2⟩
      simpa only [ENNReal.toNNReal_coe] using (show X.path (Real.toNNReal (q.1 : ℝ)) w < 0 from hq)
  rw [he]
  refine MeasurableSet.iUnion fun q => ?_
  have hqr : Measurable[F r] (X.path (Real.toNNReal (q.1 : ℝ))) := hF _ _ q.2.le
  exact ((F.le_rightCont) r) _ (hqr measurableSet_Iio)
