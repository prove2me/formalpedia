-- Prove2me | Theorems.hex_35.hex_19.Thm_LateralTheory_CohomologicalPurity_TubeCut_LeafLocHen_of
-- name    : LateralTheory.CohomologicalPurity.TubeCut.LeafLocHen_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:39:10.166128+00:00
-- url     : https://prove2.me/theorems/35196930-a7c4-46ad-a3db-ca10adcefe5c
-- title:
--   Tube Cut: Leaf Loc Hen of
-- statement:
--   The Tube Cut construction uses the Leaf Loc Hen of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafLocHenPf.lean#L41-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafLocHenPf.lean#L41-L72

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_2c.hex_7d.Def_Development_EtaleCohomology_CohomologicalPurity_LeafLocHenPf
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

theorem LateralTheory.CohomologicalPurity.TubeCut.LeafLocHen_of (hI : LeafIndExc) (hZ : LeafZ) (hA : LeafAbv) : LeafLocHen := by sorry
