-- Prove2me | solution 1 for GlobalTheory.FinGL.SortWh.lt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:47:10.168749+00:00
-- url     : https://prove2.me/submissions/8170e1ca-3962-4547-9a94-c980b936239a

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_d3.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoindEigenSortingPermEqLeviWhittaker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.SortWh
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {F : Type} [Field F] {r : ℕ}
variable {b : Fin r → ℕ} {j : ℕ} {w : Equiv.Perm (Fin r)}
namespace GlobalTheory.FinGL.SortWh
theorem _root_.solution (h1 : ∀ a c : Fin r, a < c → b (w a) = b (w c) → w a < w c) {a c : Fin r} (h : b (w a) = b (w c)) :
    a < c ↔ w a < w c := by
  refine ⟨fun hac => h1 a c hac h, fun hw => ?_⟩
  rcases lt_trichotomy a c with h' | h' | h'
  · exact h'
  · subst h'; exact absurd hw (lt_irrefl _)
  · exact absurd (h1 c a h' h.symm) (not_lt.2 hw.le)
end GlobalTheory.FinGL.SortWh
