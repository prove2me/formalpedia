-- Prove2me | Theorems.hex_0c.hex_2e.Thm_GlobalTheory_ZH_CombLocus_opens_eq_of_field_points
-- name    : GlobalTheory.ZH.CombLocus.opens_eq_of_field_points
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:24:55.791516+00:00
-- url     : https://prove2.me/theorems/0c2edfdc-7d0a-5506-9bcb-1e876c4fbba8
-- title:
--   Comb Locus: opens eq of field points
-- statement:
--   The Comb Locus construction uses the opens eq of field points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IsAffineOpenOfLocalSectionCombinationLocus.lean#L46-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IsAffineOpenOfLocalSectionCombinationLocus.lean#L46-L57

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_d6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOpenNonzeroLocusOfUniversallyClosed
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_e8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsAffineOpenOfLocalSectionCombinationLocus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.CombLocus

theorem GlobalTheory.ZH.CombLocus.opens_eq_of_field_points {X : Scheme.{0}} {U V : X.Opens}
    (h : ∀ (K : Type) [Field K] (y : Sp K ⟶ X), ⊤ ≤ y ⁻¹ᵁ U ↔ ⊤ ≤ y ⁻¹ᵁ V) : U = V := by sorry
