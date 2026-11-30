-- Prove2me | solution 1 for GlobalTheory.CMVal.ObjModel.summable_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:40:32.012252+00:00
-- url     : https://prove2.me/submissions/ad2f927f-45a0-4b32-aef6-e27fb278be89

import Mathlib
import Definitions.hex_d5.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EntireEqOfHalfPlane
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_61.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMul
import Definitions.hex_f2.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOfVal
import Definitions.hex_31.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasSumZeroOfTwoLe
import Theorems.hex_74.hex_f2.Thm_GlobalTheory_CMVal_ObjModel_lattice_top_one
import Theorems.hex_41.hex_ad.Thm_GlobalTheory_CMVal_ObjModel_summable_int
import Theorems.hex_be.hex_c6.Thm_GlobalTheory_CMVal_ObjModel_norm_term_unit
import Theorems.hex_51.hex_30.Thm_GlobalTheory_CMVal_out_mem_lattice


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
theorem _root_.solution {φ : E →+* ℂ} (h : IsCMType fun _ : Unit => φ) (h2 : Module.finrank ℚ E = 2) (k κ : ℕ) {σ : ℂ}
    (hσ : 1 < (k : ℝ) / 2 + σ.re) :
    Summable fun q : modUnits (lattice (⊤ : Ideal (OF E)) 1) => term (fun _ : Unit => φ) k (fun _ => κ) σ q.1.out := by
  choose b hb using fun q : modUnits (lattice (⊤ : Ideal (OF E)) 1) => (lattice_top_one _).1 (out_mem_lattice q).1
  have hi : Function.Injective b := fun q q' hq => Subtype.ext (Quotient.out_injective (by rw [hb, hb, hq]))
  refine Summable.of_norm (((summable_int h h2 (r := -(k : ℝ) - 2 * σ.re) (by linarith)).comp_injective hi).congr fun q => ?_)
  rw [norm_term_unit φ k κ σ (out_mem_lattice q).2, hb]
  rfl
end GlobalTheory.CMVal.ObjModel
