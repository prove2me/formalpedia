-- Prove2me | solution 1 for GlobalTheory.T.exists_le_mem_pow_of_mul_mem_pow_of_nonZeroDivisor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:48:57.374482+00:00
-- url     : https://prove2.me/submissions/4dd89bd0-1ac4-4cb7-aa4c-1e371bc1d176

import Mathlib
import Definitions.hex_20.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_ExistsLeMemPowOfMulMemPowOfNonZeroDivisor
import Definitions.hex_b1.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDefs
import Definitions.hex_a6.hex_77.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_ExistsLeMemPowOfMulMemPowOfNonZeroDivisorStatement
import Theorems.hex_2f.hex_4a.Thm_GlobalTheory_exists_pow_mem_of_mul_mem_pow
import Theorems.hex_00.hex_83.Thm_UpperTheory_Reformulated_B_Qg1_exists_pow_mem_of_mul_mem_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (m : Ideal A) (δ : A), (∀ a, δ * a = 0 → a = 0) → ∀ j : ℕ, ∃ k : ℕ, j ≤ k ∧ ∀ a, δ * a ∈ m ^ k → a ∈ m ^ j := by
  first | exact @GlobalTheory.exists_pow_mem_of_mul_mem_pow | exact GlobalTheory.exists_pow_mem_of_mul_mem_pow | (intros; apply GlobalTheory.exists_pow_mem_of_mul_mem_pow <;> assumption)
end _root_.GlobalTheory.T
