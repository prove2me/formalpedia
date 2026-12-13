-- Prove2me | solution 1 for RefractedLevy2010.Bridges.belowThresholdBandGeometry
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:56:51.159216+00:00
-- url     : https://prove2.me/submissions/99e2cb41-07fa-45df-98c6-3bb3505bc86e

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_02.hex_46.Thm_RefractedLevy2010_Bridges_refractedBeforeThreshold
import Theorems.hex_a7.hex_18.Thm_RefractedLevy2010_Bridges_upperAtRefractionThreshold
import Theorems.hex_0d.hex_92.Thm_RefractedLevy2010_Bridges_lowerBeforeRefractionThreshold
import Theorems.hex_bf.hex_43.Thm_RefractedLevy2010_Bridges_distinctPassageNoFiniteTie
import Theorems.hex_da.hex_ea.Thm_RefractedLevy2010_Bridges_refractedPathsHaveNoPositiveJumps
import Theorems.hex_b4.hex_17.Thm_RefractedLevy2010_Bridges_upperPassageAtLevel

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b x a : ℝ) (hδ : 0 ≤ δ) (hx : 0 ≤ x) (hxb : x ≤ b) (hb : 0 < b) (hba : b < a)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U) :
    let Y := baseProcess X x
    ∀ᵐ ω ∂P,
      upper U b ω = upper Y b ω ∧
      (upper U b ω < min (lower U 0 ω) (upper U a ω) ↔ upper Y b ω < lower Y 0 ω) ∧
      (upper U b ω < min (lower U 0 ω) (upper U a ω) →
        U (upper U b ω).toNNReal ω = b) ∧
      min (upper U b ω) (min (lower U 0 ω) (upper U a ω)) =
        min (lower Y 0 ω) (upper Y b ω) ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ upper U b ω → U t ω = Y t ω := by
  let Y := baseProcess X x
  filter_upwards [hU.2.2,Bridges.refractedBeforeThreshold X δ b x U hU,
    Bridges.upperAtRefractionThreshold X δ b x hδ U hU,
    Bridges.lowerBeforeRefractionThreshold X δ b x 0 hδ U hU,
    Bridges.refractedPathsHaveNoPositiveJumps X δ b x U hU] with ω hun hpre hUp hDown hj
  let T := upper U b ω
  let L := lower U 0 ω
  let H := upper U a ω
  let T' := upper Y b ω
  let L' := lower Y 0 ω
  have h0 : U 0 ω = x := by simpa [X.X_zero] using hun 0
  have h0' : Y 0 ω = x := by simp [Y,baseProcess,X.X_zero]
  change T = T' at hUp
  change (L < T ↔ L' < T') at hDown
  have hTH : T ≤ H := by
    apply le_iInf₂
    intro t ht
    exact (iInf_le _ t).trans (iInf_le _ ⟨ht.1,hba.trans ht.2⟩)
  have hTie : L = T → T = ⊤ :=
    Bridges.distinctPassageNoFiniteTie U ω (hU.2.1.2.1 ω) b 0
      (h0 ▸ hx) (h0 ▸ hxb) hb
  have hTie' : L' = T' → T' = ⊤ :=
    Bridges.distinctPassageNoFiniteTie Y ω (fun t => continuousWithinAt_const.add (X.rightCont ω t)) b 0
      (h0' ▸ hx) (h0' ▸ hxb) hb
  have hLt : T < L ↔ T' < L' := by
    constructor
    · intro h
      rcases lt_trichotomy T' L' with u|u|u
      · exact u
      · exact False.elim ((h.trans_le le_top).ne (hUp.trans (hTie' u.symm)))
      · exact False.elim (h.not_ge (hDown.mpr u).le)
    · intro h
      rcases lt_trichotomy T L with u|u|u
      · exact u
      · exact False.elim ((h.trans_le le_top).ne (hUp.symm.trans (hTie u.symm)))
      · exact False.elim (h.not_ge (hDown.mp u).le)
  have hTval (hTf : T < ⊤) : U T.toNNReal ω = b :=
    Bridges.upperPassageAtLevel U ω (hU.2.1.2.1 ω) (hU.2.1.2.2 ω) hj b
      (h0 ▸ hxb) T.toNNReal (ENNReal.coe_toNNReal hTf.ne).symm
  have hTH' (hTf : T < ⊤) : T < H := by
    refine lt_of_le_of_ne hTH fun ht => ?_
    have hc : upper U a ω = (T.toNNReal : ℝ≥0∞) := ht.symm.trans (ENNReal.coe_toNNReal hTf.ne).symm
    have hA := Bridges.upperPassageAtLevel U ω (hU.2.1.2.1 ω) (hU.2.1.2.2 ω) hj a
      (h0 ▸ hxb.trans hba.le) T.toNNReal hc
    exact hba.ne ((hTval hTf).symm.trans hA)
  have hEqMin : min T L = min L' T' := by
    have hp (t : ℝ≥0) (ht : (t : ℝ≥0∞) ≤ T) : U t ω = Y t ω := hpre t ht
    have hA : min T L ≤ L' := by
      apply le_iInf₂
      intro t ht
      by_cases h : (t : ℝ≥0∞) ≤ T
      · exact (min_le_right _ _).trans ((iInf_le _ t).trans (iInf_le _ ⟨ht.1, hp t h ▸ ht.2⟩))
      · exact (min_le_left _ _).trans (le_of_not_ge h)
    have hB : min L' T' ≤ L := by
      apply le_iInf₂
      intro t ht
      by_cases h : (t : ℝ≥0∞) ≤ T
      · exact (min_le_left _ _).trans ((iInf_le _ t).trans (iInf_le _ ⟨ht.1, hp t h ▸ ht.2⟩))
      · exact (min_le_right _ _).trans (hUp.symm.le.trans (le_of_not_ge h))
    exact le_antisymm (le_min hA ((min_le_left _ _).trans hUp.le))
      (le_min ((min_le_right _ _).trans hUp.symm.le) hB)
  refine ⟨hUp,?_,?_,?_,hpre⟩
  · exact ⟨fun h => hLt.mp (lt_min_iff.mp h).1, fun h => lt_min (hLt.mpr h) (hTH' ((hLt.mpr h).trans_le le_top))⟩
  · exact fun h => hTval (h.trans_le le_top)
  · change min T (min L H) = min L' T'
    rwa [← min_assoc,min_eq_left ((min_le_left T L).trans hTH)]
