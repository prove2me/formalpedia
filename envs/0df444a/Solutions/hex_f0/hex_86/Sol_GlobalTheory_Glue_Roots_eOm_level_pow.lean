-- Prove2me | solution 1 for GlobalTheory.Glue.Roots.eOm_level_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:00:23.783549+00:00
-- url     : https://prove2.me/submissions/8ebcd1d0-b969-4b97-acf2-e28a611ba0c1

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_e2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEqExpOfRat
import Definitions.hex_e4.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsPrimitiveRootEOmLevel
import Theorems.hex_2f.hex_52.Thm_GlobalTheory_Glue_Roots_eOm_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Glue GlobalTheory.Glue.Roots
open GlobalTheory.KZ GlobalTheory.K5
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
namespace GlobalTheory.Glue.Roots
theorem _root_.solution (ε : Ω →+* ℂ) {N : ℕ} (hN : N ≠ 0) (l m : ℕ) :
    eOm ε (1 / ((N : ℚ) * (l : ℚ) ^ m)) ^ N = zt ε l m := by
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN
  rw [zt, eOm_pow]
  congr 1
  rw [one_div, one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ hN', one_mul]
end GlobalTheory.Glue.Roots
