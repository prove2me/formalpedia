-- Prove2me | solution 1 for GlobalTheory.T.compact_torus_quotient_integration
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:57:12.326134+00:00
-- url     : https://prove2.me/submissions/675f1b7d-d9f8-4d7e-aa70-f2b2275ef63b

import Mathlib
import Definitions.hex_3f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactTorusQuotientIntegration
import Mathlib
import Definitions.hex_cb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordMeasure
import Definitions.hex_18.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactTorusQuotientIntegrationStatement
import Theorems.hex_3e.hex_f8.Thm_GlobalTheory_ParabolicCoord_coordMeasure_map_mul_left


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K]
    (T : Type) [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [LocallyCompactSpace T] [SecondCountableTopology T]
    [T2Space T] [MeasurableSpace T] [BorelSpace T]
    (Q : Subgroup G) (κ : K →* G) (m : T →* G) (δ : T →* ℝ≥0) (μK : Measure K) (μT : Measure T) (μQ : Measure Q),
    IsClosed (Q : Set G) → Continuous κ → Topology.IsClosedEmbedding m → Continuous δ → μK.IsHaarMeasure → μT.IsHaarMeasure → μQ.IsHaarMeasure →
    ∀ q ∈ Q, (GlobalTheory.ParabolicCoord.coordMeasure Q κ m δ μQ μT μK).map (fun x => q * x) = GlobalTheory.ParabolicCoord.coordMeasure Q κ m δ μQ μT μK := by
  first | exact @GlobalTheory.ParabolicCoord.coordMeasure_map_mul_left | exact GlobalTheory.ParabolicCoord.coordMeasure_map_mul_left | (intros; apply GlobalTheory.ParabolicCoord.coordMeasure_map_mul_left <;> assumption)
end _root_.GlobalTheory.T
