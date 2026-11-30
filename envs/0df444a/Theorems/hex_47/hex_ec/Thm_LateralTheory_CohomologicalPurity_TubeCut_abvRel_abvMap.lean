-- Prove2me | Theorems.hex_47.hex_ec.Thm_LateralTheory_CohomologicalPurity_TubeCut_abvRel_abvMap
-- name    : LateralTheory.CohomologicalPurity.TubeCut.abvRel_abvMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:33:33.902847+00:00
-- url     : https://prove2.me/theorems/47ecb3ce-1ac3-5e17-90b8-5d918a2f3d52
-- title:
--   Tube Cut: abv Rel abv Map
-- statement:
--   The Tube Cut construction uses the abv Rel abv Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTubeCut.lean#L150-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTubeCut.lean#L150-L152

import Definitions.hex_31.hex_b3.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCutHoc
import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
attribute [instance] Sys.ord
variable {d : ℕ}

theorem LateralTheory.CohomologicalPurity.TubeCut.abvRel_abvMap {X : Scheme.{0}} (U : X.Opens) {E' E : Spc} (a : E' ⟶ E) (π' : E' ⟶ sch.obj X) (π : E ⟶ sch.obj X)
    (h : a ≫ π = π') : abvRel U a π' π h ≫ abvMap U π = abvMap U π' := by sorry
