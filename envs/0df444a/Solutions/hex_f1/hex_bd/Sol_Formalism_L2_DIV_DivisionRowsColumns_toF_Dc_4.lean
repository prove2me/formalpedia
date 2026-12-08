-- Prove2me | solution 4 for Formalism.L2.DIV.DivisionRowsColumns.toF_Dc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:06:09.801602+00:00
-- url     : https://prove2.me/submissions/61a4aa6c-bd98-4349-a7fe-09e7a507cea3

import Mathlib
import Definitions.hex_89.hex_2a.Def_Formalism_LocalToGlobal_Divisibility_LinkDIVL2R3Rec
import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_ca.hex_97.Def_Formalism_LocalToGlobal_HilbertRowConditions_ColumnsFunctionAtSubspaces
import Definitions.hex_d1.hex_3a.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeTied
import Theorems.hex_ec.hex_35.Thm_Formalism_MainNotions_S_ArithAx_toF
import Theorems.hex_07.hex_8b.Thm_Formalism_MainNotions_WeightFamilies_AdmFK_toF
import Theorems.hex_10.hex_fe.Thm_Formalism_MainNotions_WeightFamilies_MeanLogSupLowerBoundFamilyGivenPolynomial_toF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions
variable {D : D7}
attribute [instance] DivisionRowsColumns.grp DivisionRowsColumns.fin
theorem solution {L : SizeData₂ D} (R : DivisionRowsColumns L) (Zs : DefSub R.A3.fam3.amb3) : (R.toF.fc Zs).Dc = R.c.face Zs := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold R.toF.fc; try unfold R.c.face; first | rfl | ring | abel | norm_num | simp_all | grind)
