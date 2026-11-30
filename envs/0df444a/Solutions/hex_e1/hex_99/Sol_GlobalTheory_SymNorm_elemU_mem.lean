-- Prove2me | solution 1 for GlobalTheory.SymNorm.elemU_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T06:15:49.121933+00:00
-- url     : https://prove2.me/submissions/53200a4d-1eae-446e-9e3d-9b2abaefe68a

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_0f.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormaliserUnipSymCharPattern
import Theorems.hex_cc.hex_7c.Thm_GlobalTheory_SymNorm_elemU_apply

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
theorem _root_.solution {ρ κ : ℕ} {p q : Fin n} (h : Prec ρ κ p q) (hpq : p ≠ q) (s : k) :
    elemU p q hpq s ∈ unipSym k n ρ κ := by
  refine ⟨⟨fun i j hij => ?_, fun i => ?_⟩, fun i j h0 h1 h2 => ?_⟩
  · have hij' : j.val < i.val := hij
    rw [elemU_apply, one_apply_ne (fun e => by rw [e] at hij'; omega), single_apply, if_neg, zero_add]
    rintro ⟨rfl, rfl⟩; unfold Prec at h; omega
  · rw [elemU_apply, one_apply_eq, single_apply, if_neg, add_zero]
    rintro ⟨rfl, rfl⟩; exact hpq rfl
  · rw [elemU_apply, one_apply_ne (fun e => by rw [e] at h1; omega), single_apply, if_neg, zero_add]
    rintro ⟨rfl, rfl⟩; unfold Prec at h; omega
end GlobalTheory.SymNorm
