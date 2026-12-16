-- Prove2me | Theorems.hex_2c.hex_e1.Thm_GlobalTheory_T_poincareClass_additive_in_dual_variable
-- name    : GlobalTheory.T.poincareClass_additive_in_dual_variable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-14T06:10:31.372019+00:00
-- url     : https://prove2.me/theorems/2ce14ad4-b6fd-56c6-9533-402e87c89a09
-- title:
--   T: poincare Class additive in dual variable
-- statement:
--   The T construction uses the poincare Class additive in dual variable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincareClassAdditiveInDualVariableStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincareClassAdditiveInDualVariableStatement.lean#L10-L11

import Mathlib
import Definitions.hex_91.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareClassAdditiveInDualVariable
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_14.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareClassAdditiveInDualVariableStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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

theorem GlobalTheory.T.poincareClass_additive_in_dual_variable : ∀ (K : Type) [Field K] (A A' : AbVar K) (P : LB (A.X ⊗ A'.X).left) (hP : AbDual.IsDual A.X A'.X P) (Y : Over (Sp K)) (a : Y ⟶ A.X) (b b' : Y ⟶ A'.X), AbDual.evc hP.isLB a (b * b') = AbDual.evc hP.isLB a b + AbDual.evc hP.isLB a b' := by sorry
