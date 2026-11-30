-- Prove2me | solution 1 for GlobalTheory.PDA.stdPoly_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:16:45.736386+00:00
-- url     : https://prove2.me/submissions/cabfa943-4891-400a-9eba-14f064f1844c

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Theorems.hex_b8.hex_34.Thm_GlobalTheory_PDA_PDPoly_e_one_pow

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
open DividedPowers
open GlobalTheory GlobalTheory.PDA
variable {B : Type} [CommRing B] {J : Ideal B}
attribute [instance] PDPoly.ring PDPoly.alg
open Polynomial TensorProduct
namespace GlobalTheory.PDA
theorem _root_.solution : (stdPoly (ZMod 2)).e 1 ^ 2 = 0 ∧ (stdPoly (ZMod 2)).e 2 ≠ 0 := by
  refine ⟨?_, (stdPoly (ZMod 2)).e.ne_zero 2⟩
  rw [PDPoly.e_one_pow, ← map_natCast (algebraMap (ZMod 2) _), show ((Nat.factorial 2 : ℕ) : ZMod 2) = 0 by decide,
    map_zero, zero_mul]
end GlobalTheory.PDA
