-- Prove2me | Theorems.hex_3e.hex_f8.Thm_GlobalTheory_ParabolicCoord_coordMeasure_map_mul_left
-- name    : GlobalTheory.ParabolicCoord.coordMeasure_map_mul_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:46:34.786298+00:00
-- url     : https://prove2.me/theorems/3ef89952-02c4-5333-888a-8da2332ad688
-- title:
--   Parabolic Coord: coord Measure map mul left
-- statement:
--   The Parabolic Coord construction uses the coord Measure map mul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactTorusQuotientIntegration.lean#L8-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactTorusQuotientIntegration.lean#L8-L42

import Mathlib
import Definitions.hex_cb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordMeasure
import Definitions.hex_3f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactTorusQuotientIntegration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal
open GlobalTheory GlobalTheory.ParabolicCoord

theorem GlobalTheory.ParabolicCoord.coordMeasure_map_mul_left : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K]
    (T : Type) [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [LocallyCompactSpace T] [SecondCountableTopology T]
    [T2Space T] [MeasurableSpace T] [BorelSpace T]
    (Q : Subgroup G) (κ : K →* G) (m : T →* G) (δ : T →* ℝ≥0) (μK : Measure K) (μT : Measure T) (μQ : Measure Q),
    IsClosed (Q : Set G) → Continuous κ → Topology.IsClosedEmbedding m → Continuous δ → μK.IsHaarMeasure → μT.IsHaarMeasure → μQ.IsHaarMeasure →
    ∀ q ∈ Q, (GlobalTheory.ParabolicCoord.coordMeasure Q κ m δ μQ μT μK).map (fun x => q * x) = GlobalTheory.ParabolicCoord.coordMeasure Q κ m δ μQ μT μK := by sorry
