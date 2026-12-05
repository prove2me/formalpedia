-- Prove2me | solution 1 for GlobalTheory.FlagAnti.swapAt_conj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:13:14.535192+00:00
-- url     : https://prove2.me/submissions/b7978592-02a9-400b-b8b6-84989526de15

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_71.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RenameSwapAtMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagAnti
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
theorem solution (τ : ι) {a b c : Fin N} (hab : a ≠ b) (hac : a ≠ c) :
    swapAt τ b c ∘ swapAt τ a b ∘ swapAt τ b c = swapAt τ a c := by
  funext x
  have e := congrArg (fun w : Equiv.Perm (Fin N) => w x.2) (Equiv.swap_mul_swap_mul_swap hab hac)
  simp only [Equiv.Perm.mul_apply] at e
  by_cases h : x.1 = τ
  · simp [swapAt, h, e, Equiv.swap_comm c a]
  · simp [swapAt, h]
