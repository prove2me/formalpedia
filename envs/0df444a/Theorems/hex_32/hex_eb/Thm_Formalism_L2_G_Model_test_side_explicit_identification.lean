-- Prove2me | Theorems.hex_32.hex_eb.Thm_Formalism_L2_G_Model_test_side_explicit_identification
-- name    : Formalism.L2.G.Model.test_side_explicit_identification
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:21:19.655951+00:00
-- url     : https://prove2.me/theorems/32eb488a-1001-5fa7-8835-4241f49dee54
-- title:
--   Model: test side explicit identification
-- statement:
--   The Model construction uses the test side explicit identification property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/JetMatrixAlgebra.lean#L257-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/JetMatrixAlgebra.lean#L257-L323

import Definitions.hex_d9.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_BaseMatrixAlgebra
import Definitions.hex_8c.hex_3c.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FormCoreSKXOf
import Definitions.hex_23.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_JetMatrixAlgebra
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

theorem Formalism.L2.G.Model.test_side_explicit_identification : Formalism.MainNotions.TestSideCounting.RestTSX := by sorry
