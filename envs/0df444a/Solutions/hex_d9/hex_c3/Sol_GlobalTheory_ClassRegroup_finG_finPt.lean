-- Prove2me | solution 1 for GlobalTheory.ClassRegroup.finG_finPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:20:45.365114+00:00
-- url     : https://prove2.me/submissions/501e63f9-383c-4ea4-8b79-a9a339e8eea4

import Mathlib
import Definitions.hex_58.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ClassSumIntegral
import Definitions.hex_97.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GamOrdNeZero
import Definitions.hex_ff.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryGroupAdelicClassesViaFiniteAdelicPart
import Definitions.hex_81.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralEqVolMulSum
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory Formalism.L2.Theta
open Formalism.IndefR
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ClassRegroup
open GlobalTheory.FunObj
variable {D : D7}
namespace GlobalTheory.ClassRegroup
theorem _root_.solution (V : HSp D) (g : GA D V) : finG V (finPt V g) = Lev.finE V g := by
  have h : gfcToGf V (finPt V g) = (finHom V).rangeRestrict g := (finEquiv V).apply_symm_apply _
  have h2 : finHom V (finPt V g).1 = finHom V g := congrArg Subtype.val h
  show Formalism.UG.bc (Lev.swapAE D) (finHom V (finPt V g).1) = Formalism.UG.bc (Lev.swapAE D) (finHom V g)
  rw [h2]
end GlobalTheory.ClassRegroup
