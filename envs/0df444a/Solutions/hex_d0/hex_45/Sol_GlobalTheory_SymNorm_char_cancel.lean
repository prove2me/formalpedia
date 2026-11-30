-- Prove2me | solution 1 for GlobalTheory.SymNorm.char_cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:41:55.995052+00:00
-- url     : https://prove2.me/submissions/63600dbf-5268-4240-97b9-b7de80b369f7

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_0f.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormaliserUnipSymCharPattern

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG Formalism.L2.DIV GlobalTheory.LevNorm
open GlobalTheory GlobalTheory.SymNorm
variable {k : Type} [Field k] {n : ℕ}
namespace GlobalTheory.SymNorm
theorem _root_.solution (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) {A B : k} (h : ∀ s : k, ψ (s * A) = ψ (s * B)) : A = B := by
  by_contra hne
  obtain ⟨x, hx⟩ := AddChar.ne_one_iff.1 hψ
  have hAB : A - B ≠ 0 := sub_ne_zero.2 hne
  have e : x / (A - B) * A = x / (A - B) * B + x := by field_simp; ring
  have h1 := h (x / (A - B))
  rw [e, AddChar.map_add_eq_mul] at h1
  have h0 : ψ (x / (A - B) * B) ≠ 0 := fun h0 => by
    have := AddChar.map_add_eq_mul ψ (x / (A - B) * B) (-(x / (A - B) * B))
    rw [add_neg_cancel, AddChar.map_zero_eq_one, h0, zero_mul] at this
    exact one_ne_zero this
  exact hx (mul_left_cancel₀ h0 (by rw [mul_one]; exact h1))
end GlobalTheory.SymNorm
