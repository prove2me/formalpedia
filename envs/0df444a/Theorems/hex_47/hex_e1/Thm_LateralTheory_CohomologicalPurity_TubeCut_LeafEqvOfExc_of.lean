-- Prove2me | Theorems.hex_47.hex_e1.Thm_LateralTheory_CohomologicalPurity_TubeCut_LeafEqvOfExc_of
-- name    : LateralTheory.CohomologicalPurity.TubeCut.LeafEqvOfExc_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:44:32.832467+00:00
-- url     : https://prove2.me/theorems/47e1c848-6c2b-59c7-a274-956be87a25fa
-- title:
--   Tube Cut: Leaf Eqv Of Exc of
-- statement:
--   The Tube Cut construction uses the Leaf Eqv Of Exc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafEqvOfExcPf.lean#L148-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafEqvOfExcPf.lean#L148-L178

import Definitions.hex_98.hex_c8.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcLevelPf
import Definitions.hex_61.hex_94.Def_Development_EtaleCohomology_CohomologicalPurity_LeafEqvOfExcPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC AlgebraicGeometry CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
open LateralTheory.CohomologicalPurity.EquivalenceOfExcision

theorem LateralTheory.CohomologicalPurity.TubeCut.LeafEqvOfExc_of (hR : LeafRel) : LeafEqvOfExc := by sorry
