-- Prove2me | solution 1 for GlobalTheory.T.exists_stable_character_flag_of_charpoly_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:02:53.835564+00:00
-- url     : https://prove2.me/submissions/0120fa79-1b87-408a-9db7-8bbaa0f8fe47

import Mathlib
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStableCharacterFlagOfCharpolyFactor
import Mathlib
import Definitions.hex_d9.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStableCharacterFlagOfCharpolyFactorStatement
import Theorems.hex_36.hex_1c.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_main
import Theorems.hex_fd.hex_3b.Thm_GlobalTheory_CharFlag_main
import Theorems.hex_7c.hex_42.Thm_GlobalTheory_SSRank_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k Γ : Type) [Field k] [Group Γ] (n a t : ℕ) (r : Γ →* GL (Fin n) k) (ρ : Γ →* GL (Fin a) k) (ψ : Fin t → Γ →* kˣ), a + t = n → (∀ g, (r g : Matrix (Fin n) (Fin n) k).charpoly = (ρ g : Matrix (Fin a) (Fin a) k).charpoly * ∏ s, (Polynomial.X - Polynomial.C ((ψ s g : kˣ) : k))) → ∃ (R : ℕ) (V : Fin (R + 1) → Submodule k (Fin n → k)) (rs : Fin t → Fin R), V 0 = ⊥ ∧ V (Fin.last R) = ⊤ ∧ Monotone V ∧ (∀ g j x, x ∈ V j → (r g : Matrix (Fin n) (Fin n) k).mulVec x ∈ V j) ∧ Function.Injective rs ∧ ∀ s, ∃ x ∈ V (rs s).succ, x ∉ V (rs s).castSucc ∧ V (rs s).succ = V (rs s).castSucc ⊔ Submodule.span k {x} ∧ ∀ g, (r g : Matrix (Fin n) (Fin n) k).mulVec x - ((ψ s g : kˣ) : k) • x ∈ V (rs s).castSucc := by
  first | exact @GlobalTheory.CharFlag.main | exact GlobalTheory.CharFlag.main | (intros; apply GlobalTheory.CharFlag.main <;> assumption)
end _root_.GlobalTheory.T
