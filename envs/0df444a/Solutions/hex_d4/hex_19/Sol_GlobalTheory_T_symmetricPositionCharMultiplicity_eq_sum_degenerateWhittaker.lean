-- Prove2me | solution 1 for GlobalTheory.T.symmetricPositionCharMultiplicity_eq_sum_degenerateWhittaker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:33:28.058247+00:00
-- url     : https://prove2.me/submissions/2206b777-c97e-4cce-a0f1-7d4077abb565

import Mathlib
import Definitions.hex_d8.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricPositionCharMultiplicityEqSumDegenerate
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_59.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricPositionCharMultiplicityEqSumDegenerateStatement
import Theorems.hex_4b.hex_9b.Thm_GlobalTheory_FinGL_PosOne_nPos_zero_eq_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.FinGL Formalism.L2.DIV Module
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [Fintype F] (ψ : AddChar F ℂ), ψ ≠ 1 → ∀ (r : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (τ : Representation ℂ (GL (Fin r) F) V) (k : ℕ), k + 1 ≤ r → nPos ψ τ 0 k = ∑ j ∈ Finset.range (k + 1), gam (Fintype.card F) (k - j) * whCut ψ τ j := by
  first | exact @GlobalTheory.FinGL.PosOne.nPos_zero_eq_sum | exact GlobalTheory.FinGL.PosOne.nPos_zero_eq_sum | (intros; apply GlobalTheory.FinGL.PosOne.nPos_zero_eq_sum <;> assumption)
end _root_.GlobalTheory.T
