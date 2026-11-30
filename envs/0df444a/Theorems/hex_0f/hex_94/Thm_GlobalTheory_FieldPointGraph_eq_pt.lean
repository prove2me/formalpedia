-- Prove2me | Theorems.hex_0f.hex_94.Thm_GlobalTheory_FieldPointGraph_eq_pt
-- name    : GlobalTheory.FieldPointGraph.eq_pt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:34:46.55727+00:00
-- url     : https://prove2.me/theorems/0f9432ce-a948-4eba-857a-fe18e80ac244
-- title:
--   Field Point Graph: eq pt
-- statement:
--   The Field Point Graph construction uses the eq pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHomOfFieldPointRelationProper.lean#L19-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHomOfFieldPointRelationProper.lean#L19-L19

import Mathlib
import Definitions.hex_64.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIsoOfIsProperOfExistsUniqueFieldPointOfIsInteg
import Definitions.hex_fb.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricallyReducedOfPerfectField
import Definitions.hex_46.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomOfFieldPointRelationProper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.FieldPointGraph

theorem GlobalTheory.FieldPointGraph.eq_pt {K : Type} [Field K] (t : Sp K) : t = pt K := by sorry
