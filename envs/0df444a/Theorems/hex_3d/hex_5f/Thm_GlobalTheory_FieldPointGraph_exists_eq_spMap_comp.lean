-- Prove2me | Theorems.hex_3d.hex_5f.Thm_GlobalTheory_FieldPointGraph_exists_eq_spMap_comp
-- name    : GlobalTheory.FieldPointGraph.exists_eq_spMap_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:34:29.461807+00:00
-- url     : https://prove2.me/theorems/3d5fd295-7051-400c-8936-92a6c6f5c33e
-- title:
--   Field Point Graph: exists eq sp Map comp
-- statement:
--   The Field Point Graph construction uses the exists eq sp Map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHomOfFieldPointRelationProper.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHomOfFieldPointRelationProper.lean#L21-L25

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

theorem GlobalTheory.FieldPointGraph.exists_eq_spMap_comp {X : Scheme.{0}} {K : Type} [Field K] (c : Sp K ⟶ X) {x : X}
    (hx : c (pt K) = x) :
    ∃ ι : X.residueField x →+* K, c = spMap ι ≫ X.fromSpecResidueField x := by sorry
