-- Prove2me | solution 1 for Formalism.L2.DIV.Compl3.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T14:13:30.389566+00:00
-- url     : https://prove2.me/submissions/b99ae5c3-4eca-4b81-be72-2504f3597899

import Mathlib
import Definitions.hex_b4.hex_fa.Def_Formalism_LocalToGlobal_Divisibility_ConstantGeTwentyEight
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_1f.hex_55.Def_Formalism_LocalToGlobal_Divisibility_NumbersLink
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_a1.hex_21.Def_Formalism_SharpRestriction_AdmissibleParameterJoins
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_61.hex_72.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_DivisionAdmissibleFamilyOfData
import Definitions.hex_e5.hex_36.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_ValIntNonneg
import Definitions.hex_e8.hex_4d.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_ShiftIdealSgFl
import Definitions.hex_fb.hex_f6.Def_Formalism_LocalToGlobal_GroupLattices_ServJointF
import Definitions.hex_9c.hex_33.Def_Formalism_LocalToGlobal_Divisibility_LinkDIVL2R3Col
import Definitions.hex_15.hex_65.Def_Formalism_SharpRestriction_Divisibility_HookProducts_RBTieOp
import Definitions.hex_15.hex_2c.Def_Formalism_SharpRestriction_Divisibility_HookProducts_RBTieMu
import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_95.hex_35.Thm_Formalism_MainNotions_DIV_one_le_a
import Theorems.hex_35.hex_e8.Thm_Formalism_MainNotions_WeightDegreeSizes_loss_bound_nonneg
import Theorems.hex_e7.hex_ae.Thm_Formalism_MainNotions_loss_bound_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions
attribute [instance] DivisionRows.grp DivisionRows.fin
attribute [instance] DivisionPackage.plF DivisionPackage.plD
namespace Formalism.L2.DIV
namespace Compl3
theorem _root_.solution {D : D7} {L : SizeData₂ D} {Z : DivX D} {Csz C C' : ℝ} (h : Compl3 L Z Csz C) (hC : C ≤ C')
    (hLa : 0 ≤ L.La) : Compl3 L Z Csz C' := by
  intro u u'
  refine (h u u').trans (mul_le_mul_of_nonneg_right hC ?_)
  have ha : 0 ≤ L.sc.a := le_trans zero_le_one (Formalism.MainNotions.DIV.one_le_a L)
  have hT : (0 : ℝ) ≤ (D.host.TT.card : ℝ) := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ (D.R.m : ℝ) := Nat.cast_nonneg _
  have hB := Formalism.MainNotions.loss_bound_nonneg L
  positivity
end Compl3
end Formalism.L2.DIV
