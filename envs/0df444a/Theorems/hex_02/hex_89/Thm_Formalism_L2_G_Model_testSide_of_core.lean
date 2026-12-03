-- Prove2me | Theorems.hex_02.hex_89.Thm_Formalism_L2_G_Model_testSide_of_core
-- name    : Formalism.L2.G.Model.testSide_of_core
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T17:16:25.44171+00:00
-- url     : https://prove2.me/theorems/02896c9b-5f3c-5345-87b1-4a52131c7886
-- title:
--   Model: test Side of core
-- statement:
--   The Model construction uses the test Side of core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/TestSide.lean#L36-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/TestSide.lean#L36-L98

import Definitions.hex_3a.hex_a1.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSidePos
import Definitions.hex_60.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSide
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems

theorem Formalism.L2.G.Model.testSide_of_core (hC : FormCore) : TestSide := by sorry
