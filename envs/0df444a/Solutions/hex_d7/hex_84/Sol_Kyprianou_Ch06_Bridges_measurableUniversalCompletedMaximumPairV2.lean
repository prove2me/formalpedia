-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.measurableUniversalCompletedMaximumPairV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:31:16.424261+00:00
-- url     : https://prove2.me/submissions/f2f87eed-b1b7-47aa-b237-d45b4c81cd23

import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_d6.hex_7c.Thm_Kyprianou_Ch06_canonicalPathMeasurablePrefixSupremum
import Theorems.hex_2d.hex_0b.Thm_Kyprianou_Ch06_Bridges_completedEpochNearMaximumThresholdsV2
import Theorems.hex_c6.hex_6d.Thm_Kyprianou_Ch06_Bridges_nearMaximumEpochDenseObservationsV2
import Mathlib
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- A single measurable coordinate-path functional recovers completed epoch and height
for every right-continuous compact-bounded path starting at zero. -/
theorem solution :
    ∃ J : NNReal × (NNReal → Real) → NNReal × Real, Measurable J ∧
      ∀ (f : NNReal → Real), f 0 = 0 →
        (∀ t, ContinuousWithinAt f (Ici t) t) →
        (∀ t, BddAbove (f '' Icc 0 t)) → ∀ t : NNReal,
      let H := sSup (f '' Icc 0 t)
      J (t,f) = (sSup {r : NNReal | r ≤ t ∧
        ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ t ∧
          |(u:Real)-(r:Real)| < eps ∧ H-eps < f u},H) := by
  classical
  obtain ⟨M,hM,hMeq⟩ := canonicalPathMeasurablePrefixSupremum
  obtain ⟨E,hE,hEeq⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
  let q := TopologicalSpace.denseSeq NNReal
  have hq : Dense (range q) := TopologicalSpace.denseRange_denseSeq NNReal
  let H (z : NNReal × (NNReal → Real)) := (M z).toReal
  let A (n : Nat) (z : NNReal × (NNReal → Real)) := H z-1/((n:Real)+1)
  let V (n k : Nat) (z : NNReal × (NNReal → Real)) : Real :=
    if q k ≤ z.1 ∧ A n z < z.2 (q k) then (q k:Real) else 0
  let B (n : Nat) (z : NNReal × (NNReal → Real)) : Real :=
    max (if A n z < E (z.2,z.1) then (z.1:Real) else 0) (⨆ k : Nat, V n k z)
  let J (z : NNReal × (NNReal → Real)) : NNReal × Real :=
    ((⨅ n : Nat, B n z).toNNReal,H z)
  have hH : Measurable H := hM.ennreal_toReal
  have hA (n : Nat) : Measurable (A n) := hH.sub measurable_const
  have hV (n k : Nat) : Measurable (V n k) := by
    apply Measurable.ite
    · exact (measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_lt (hA n) ((measurable_pi_apply (q k)).comp measurable_snd))
    · exact measurable_const
    · exact measurable_const
  have hB (n : Nat) : Measurable (B n) :=
    (Measurable.ite (measurableSet_lt (hA n) (hE.comp (measurable_snd.prodMk measurable_fst)))
      measurable_fst.coe_nnreal_real measurable_const).max (Measurable.iSup (hV n))
  refine ⟨J,(continuous_real_toNNReal.measurable.comp (Measurable.iInf hB)).prodMk hH,?_⟩
  intro f hf hr hb t
  dsimp only
  have hn : 0 ≤ sSup (f '' Icc 0 t) := by
    rw [← hf]
    exact le_csSup (hb t) ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
  have hHeq : H (t,f) = sSup (f '' Icc 0 t) := by
    dsimp [H]
    rw [hMeq f hf hr hb t,ENNReal.toReal_ofReal hn]
  have hnear (eps : Real) (heps : 0 < eps) : ∃ u : NNReal,
      u ≤ t ∧ sSup (f '' Icc 0 t)-eps < f u := by
    have hne : (f '' Icc 0 t).Nonempty := ⟨f 0,0,⟨le_rfl,zero_le⟩,rfl⟩
    obtain ⟨_,⟨u,hu,rfl⟩,hv⟩ := (lt_csSup_iff (hb t) hne).mp (sub_lt_self _ heps)
    exact ⟨u,hu.2,hv⟩
  have h1 := Bridges.completedEpochNearMaximumThresholdsV2 f t
    (sSup (f '' Icc 0 t)) hnear
  dsimp only at h1
  have h2 (n : Nat) :
      sSup {v : Real | ∃ u : NNReal, (u:Real)=v ∧ u ≤ t ∧
        sSup (f '' Icc 0 t)-1/((n:Real)+1) < f u} = B n (t,f) := by
    rw [Bridges.nearMaximumEpochDenseObservationsV2 f t
      (sSup (f '' Icc 0 t)-1/((n:Real)+1)) q hq hr (hnear _ (by positivity))]
    simp only [B,V,A,hHeq,hEeq f hr t]
  have h3 := congrArg Real.toNNReal h1
  have hG := (by simpa only [Real.toNNReal_coe,h2] using h3.symm :
    (⨅ n : Nat, B n (t,f)).toNNReal = sSup {r : NNReal | r ≤ t ∧
      ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ t ∧
        |(u:Real)-(r:Real)| < eps ∧ sSup (f '' Icc 0 t)-eps < f u})
  exact Prod.ext hG hHeq
