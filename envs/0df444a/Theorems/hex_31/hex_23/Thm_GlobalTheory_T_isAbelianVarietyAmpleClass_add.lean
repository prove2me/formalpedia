-- Prove2me | Theorems.hex_31.hex_23.Thm_GlobalTheory_T_isAbelianVarietyAmpleClass_add
-- name    : GlobalTheory.T.isAbelianVarietyAmpleClass_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:22:18.962993+00:00
-- url     : https://prove2.me/theorems/31232a4a-9796-5d79-8281-f7bb335e5cff
-- title:
--   T: is Abelian Variety Ample Class add
-- statement:
--   The T construction uses the is Abelian Variety Ample Class add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAbelianVarietyAmpleClassAddStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAbelianVarietyAmpleClassAddStatement.lean#L10-L11

import Mathlib
import Definitions.hex_47.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianVarietyAmpleClassAdd
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_42.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianVarietyAmpleClassAddStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isAbelianVarietyAmpleClass_add : ∀ (K : Type) [Field K] (A : AbVar K) (c d : Pic A.X.left), IsAmpleCls c → IsAmpleCls d → IsAmpleCls (c + d) := by sorry
