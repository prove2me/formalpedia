-- Prove2me | solution 1 for GlobalTheory.FinDecomp.heisL_cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T12:21:20.452585+00:00
-- url     : https://prove2.me/submissions/acc8f2ae-7b52-465b-b0d5-b66b30d7c182

import Mathlib
import Definitions.hex_8e.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_JointSmooth
import Definitions.hex_dd.hex_92.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubMemOfMkEq
import Definitions.hex_fa.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisAvgInvariant
import Definitions.hex_76.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymplOInvSmulNsmul
import Definitions.hex_79.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymplOSmulAddSmulAdd
import Definitions.hex_68.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceIdemEqSingle
import Definitions.hex_4f.hex_1c.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatLevel
import Definitions.hex_b5.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatSelf
import Definitions.hex_f3.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OrientedThetaEqFiniteHeisenbergTranslatesVacua
import Theorems.hex_2a.hex_55.Thm_GlobalTheory_FinDecomp_symplO_neg_right
import Theorems.hex_02.hex_02.Thm_GlobalTheory_FinDecomp_symplO_self
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_13.hex_da.Thm_Formalism_IndefR_Fin_symplO_neg_right
import Theorems.hex_e1.hex_d7.Thm_Formalism_IndefR_Fin_symplO_zero_right
import Theorems.hex_95.hex_41.Thm_GlobalTheory_PlaceModel_heisL_heisL
import Theorems.hex_87.hex_5e.Thm_GlobalTheory_PlaceModel_symplO_zero_right
import Theorems.hex_a5.hex_30.Thm_GlobalTheory_SplitScalar_symplO_zero_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FinDecomp
open GlobalTheory.PlaceModel GlobalTheory.SeeSaw
variable {D : D7} {S T : HSp D}
namespace GlobalTheory.FinDecomp
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) (x : WO S T) (f : WO S T → ℂ) :
    heisL S T ψ x (heisL S T ψ (-x) f) = f := by
  rw [heisL_heisL, symplOH, symplO_neg_right, symplO_self, neg_zero, mul_zero, AddChar.map_zero_eq_one, one_smul,
    add_neg_cancel]
  funext w
  change ψ (symplOH S T w 0) * f (w + 0) = f w
  rw [symplOH, symplO_zero_right, mul_zero, AddChar.map_zero_eq_one, one_mul, add_zero]
end GlobalTheory.FinDecomp
