-- Prove2me | solution 1 for GlobalTheory.FinGL.RootExchange.mem_unipSym_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:47:00.967048+00:00
-- url     : https://prove2.me/submissions/c5571ef5-97f3-4a92-a290-ad1d4b0d1d97

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_91.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricPositionCharMultiplicitySuccEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.RootExchange
open Formalism.L2.DIV Module
variable {F : Type} [Field F] {r : ℕ}
namespace GlobalTheory.FinGL.RootExchange
theorem _root_.solution (ρ k : ℕ) (g : GL (Fin r) F) : g ∈ unipSym F r ρ k ↔
    g ∈ unip F r ∧ ∀ i j : Fin r, ρ ≤ i.val → i.val < ρ + k → j.val = ρ + k →
      (g : Matrix (Fin r) (Fin r) F) i j = 0 := Iff.rfl
end GlobalTheory.FinGL.RootExchange
