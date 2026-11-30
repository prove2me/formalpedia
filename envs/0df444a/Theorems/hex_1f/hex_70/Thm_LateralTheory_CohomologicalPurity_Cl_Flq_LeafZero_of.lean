-- Prove2me | Theorems.hex_1f.hex_70.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_LeafZero_of
-- name    : LateralTheory.CohomologicalPurity.Cl.Flq.LeafZero_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:41:50.797227+00:00
-- url     : https://prove2.me/theorems/1f7017f1-6522-5a37-908a-6e865bd9ebfd
-- title:
--   Flq: Leaf Zero of
-- statement:
--   The Flq construction uses the Leaf Zero of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafZeroPf.lean#L14-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafZeroPf.lean#L14-L24

import Definitions.hex_76.hex_c9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFlqPf
import Definitions.hex_c2.hex_7b.Def_Development_EtaleCohomology_CohomologicalPurity_LeafZeroPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl LateralTheory.CohomologicalPurity.Cl.Flq

theorem LateralTheory.CohomologicalPurity.Cl.Flq.LeafZero_of : LeafZero := by sorry
