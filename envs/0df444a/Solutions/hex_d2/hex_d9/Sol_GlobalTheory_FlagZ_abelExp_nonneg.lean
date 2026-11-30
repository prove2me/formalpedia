-- Prove2me | solution 1 for GlobalTheory.FlagZ.abelExp_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:05:45.346856+00:00
-- url     : https://prove2.me/submissions/91e8054b-6795-4060-b5f1-cdfb2e1c16a6

import Mathlib
import Definitions.hex_0a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelExpNonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FlagZ
namespace GlobalTheory.FlagZ
theorem _root_.solution {ι : Type} {N : ℕ} (lam : ι → Fin N → ℤ)
    (hlam : ∀ τ (a b : Fin N), a ≤ b → lam τ b ≤ lam τ a) (x : ι × Fin (N + 1)) : 0 ≤ abelExp lam x := by
  unfold abelExp
  split_ifs with h
  · exact sub_nonneg.2 (hlam _ _ _ (Fin.mk_le_mk.2 (Nat.sub_le _ _)))
  · exact le_rfl
end GlobalTheory.FlagZ
