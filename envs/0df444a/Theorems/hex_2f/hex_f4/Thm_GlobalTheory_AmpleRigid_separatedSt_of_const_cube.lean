-- Prove2me | Theorems.hex_2f.hex_f4.Thm_GlobalTheory_AmpleRigid_separatedSt_of_const_cube
-- name    : GlobalTheory.AmpleRigid.separatedSt_of_const_cube
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:32:54.194112+00:00
-- url     : https://prove2.me/theorems/2ff4ace4-8cd7-5a14-a57e-a641a322b977
-- title:
--   Ample Rigid: separated St of const cube
-- statement:
--   The Ample Rigid construction uses the separated St of const cube property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AmpleRigidSeparated.lean#L65-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AmpleRigidSeparated.lean#L65-L101

import Mathlib
import Definitions.hex_f2.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOrderSt
import Definitions.hex_5a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelExtensionOverDvr
import Definitions.hex_f2.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEffectivePicClassAddIntegral
import Definitions.hex_7a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEffectivePicClassPullbackVeryAmple
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleIffVeryAmpleBy
import Definitions.hex_12.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsIntegralOfIsAbelianSchemeField
import Definitions.hex_80.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidSeparated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AmpleRigid
open GlobalTheory.CechPic GlobalTheory.EffBound

theorem GlobalTheory.AmpleRigid.separatedSt_of_const_cube : ConstSt → CubeSt → SeparatedSt := by sorry
