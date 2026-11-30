-- Prove2me | solution 1 for GlobalTheory.FinGL.RootExchange.chi_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:50:29.013806+00:00
-- url     : https://prove2.me/submissions/03f0e34d-9fc9-41e5-8e28-02538d9167ae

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
theorem _root_.solution (ψ : AddChar F ℂ) (ρ k : ℕ) {x y : GL (Fin r) F} (hx : x ∈ unipSym F r ρ k)
    (hy : y ∈ unipSym F r ρ k) :
    ψ (edgeSum (symEdge ρ k) (x * y)) = ψ (edgeSum (symEdge ρ k) x) * ψ (edgeSum (symEdge ρ k) y) := by
  rw [← AddChar.map_add_eq_mul]
  congr 1
  exact congrArg Multiplicative.toAdd ((symHom F r ρ k).map_mul ⟨x, hx⟩ ⟨y, hy⟩)
end GlobalTheory.FinGL.RootExchange
