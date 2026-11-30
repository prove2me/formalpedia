-- Prove2me | solution 1 for GlobalTheory.CMVal.ObjModel.term_out
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:38:07.330342+00:00
-- url     : https://prove2.me/submissions/a8e98e9b-ae01-41ed-a47f-a0596cfedeb3

import Mathlib
import Definitions.hex_d5.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EntireEqOfHalfPlane
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_61.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMul
import Definitions.hex_f2.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOfVal
import Definitions.hex_31.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasSumZeroOfTwoLe
import Theorems.hex_43.hex_06.Thm_GlobalTheory_CMVal_ObjModel_term_unit
import Theorems.hex_c3.hex_fa.Thm_GlobalTheory_CMVal_term_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.ObjModel
variable {E : Type} [Field E] [NumberField E]
variable {I : Type} [Fintype I]
namespace GlobalTheory.CMVal.ObjModel
theorem _root_.solution [IsTotallyComplex E] {φ : I → E →+* ℂ} (h : IsCMType φ) (s : ℕ) (κ : I → ℕ) (σ : ℂ) (x : E) :
    term φ (2 * s) κ σ (Quotient.mk (unitRel (E := E)) x).out = term φ (2 * s) κ σ x := by
  obtain ⟨u, hu⟩ : (unitRel (E := E)).r x (Quotient.mk (unitRel (E := E)) x).out := Quotient.exact (Quotient.out_eq _).symm
  rw [hu, term_mul, term_unit h, one_mul]
end GlobalTheory.CMVal.ObjModel
