-- Prove2me | solution 1 for GlobalTheory.RowLev.tupOf_one_mem_labT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:17:46.463322+00:00
-- url     : https://prove2.me/submissions/e0440b29-7ca5-4dd7-a01c-1a941a41fc73

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_30.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_TupOfOneMemLabT
import Theorems.hex_50.hex_4c.Thm_GlobalTheory_RowLev_tupOf_apply
import Theorems.hex_a5.hex_31.Thm_Formalism_CyclotomicNorms_Sqf_coeff_monicOf_lt
import Theorems.hex_0f.hex_e7.Thm_Formalism_CyclotomicNorms_Sqf_monic_monicOf
import Theorems.hex_f0.hex_1d.Thm_Formalism_CyclotomicNorms_Sqf_natDegree_monicOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RowLev
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders Polynomial
variable (D : D7)
attribute [local instance] GlobalTheory.RowLev.factTypePrime
attribute [local instance] GlobalTheory.RowLev.neZeroTypePrime
variable {D}
namespace GlobalTheory.RowLev
theorem _root_.solution : tupOf D (fun _ _ => 1) ∈ labT D := by
  refine mem_labT.2 fun k v => ⟨Formalism.CyclotomicNorms.Sqf.monic_monicOf _, Formalism.CyclotomicNorms.Sqf.natDegree_monicOf _, ?_⟩
  rw [tupOf_apply]
  rcases Nat.eq_zero_or_pos D.R.r with h | h
  · have h1 := Formalism.CyclotomicNorms.Sqf.monic_monicOf (K := ZMod (D.host.g k)) (fun _ : Fin D.R.r => 1)
    rw [Monic, leadingCoeff, Formalism.CyclotomicNorms.Sqf.natDegree_monicOf] at h1
    exact ((congrArg (coeff _) h).symm.trans h1).trans_ne one_ne_zero
  · exact (Formalism.CyclotomicNorms.Sqf.coeff_monicOf_lt _ ⟨0, h⟩).trans_ne one_ne_zero
end GlobalTheory.RowLev
