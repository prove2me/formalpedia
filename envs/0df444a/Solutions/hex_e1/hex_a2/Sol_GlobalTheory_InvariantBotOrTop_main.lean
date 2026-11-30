-- Prove2me | solution 1 for GlobalTheory.InvariantBotOrTop.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:09:52.993719+00:00
-- url     : https://prove2.me/submissions/e70dad05-f0d5-4e9f-8c17-06af1d547725

import Mathlib
import Definitions.hex_4d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantAll
import Theorems.hex_a5.hex_5c.Thm_GlobalTheory_InvariantBotOrTop_bot_or_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.InvariantBotOrTop
open Matrix
namespace GlobalTheory.InvariantBotOrTop
theorem _root_.solution : ∀ {Γ k K : Type} [inst : Field k] [inst_1 : Field K] [inst_2 : Algebra k K] {r : ℕ} (M : Γ → Matrix (Fin r) (Fin r) k), Submodule.span k (Set.range M) = ⊤ → ∀ (W : Submodule K (Fin r → K)), (∀ (g : Γ), ∀ x ∈ W, Matrix.mulVec (Matrix.map (M g) (⇑(Algebra.algebraMap k K) : k → K)) x ∈ W) → W = ⊥ ∨ W = ⊤ := by
  intro Γ k K _ _ _ r M hM W hW
  exact bot_or_top M hM W hW
end GlobalTheory.InvariantBotOrTop
