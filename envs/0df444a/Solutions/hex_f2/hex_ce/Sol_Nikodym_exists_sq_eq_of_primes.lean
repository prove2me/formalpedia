-- Prove2me | solution 1 for Nikodym.exists_sq_eq_of_primes
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:31:51.633319+00:00
-- url     : https://prove2.me/submissions/0c4e1273-38e0-4cbf-8eca-4015e463075a

import Definitions.hex_8a.hex_88.Def_Nikodym_Construction_Count
import Definitions.hex_ed.hex_ab.Def_Nikodym_Construction_Arith
import Definitions.hex_2e.hex_26.Def_Nikodym_MultiQuadratic_Scaffold
import Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre
import Definitions.hex_bd.hex_c1.Def_Nikodym_Construction_Main
import Theorems.hex_d4.hex_b6.Thm_Nikodym_MultiQuad_exists_isSquare_of_primes


set_option autoImplicit true
open Nikodym
open Real
namespace Nikodym
theorem _root_.solution {F : Type*} [Field F] [Fintype F] (hp : (Fintype.card F).Prime)
    (hodd : Odd (Fintype.card F)) {ℓ ℓ' : ℕ} (hℓ : ℓ.Prime) (hℓ' : ℓ'.Prime) (hne : ℓ ≠ ℓ')
    (h1 : ℓ < Fintype.card F) (h2 : ℓ' < Fintype.card F) :
    ∃ (r : ℕ) (s : F), s ^ 2 = (r : F) ∧ 1 < r ∧ Squarefree r ∧ r ∣ ℓ * ℓ' := by
  rcases MultiQuad.exists_isSquare_of_primes hp hodd hℓ hℓ' h1 h2 with ⟨s, hs⟩ | ⟨s, hs⟩ | ⟨s, hs⟩
  · exact ⟨ℓ, s, by rw [sq, hs], hℓ.one_lt, hℓ.prime.squarefree, dvd_mul_right _ _⟩
  · exact ⟨ℓ', s, by rw [sq, hs], hℓ'.one_lt, hℓ'.prime.squarefree, dvd_mul_left _ _⟩
  · refine ⟨ℓ * ℓ', s, by rw [sq, hs], ?_, ?_, dvd_rfl⟩
    · exact lt_of_lt_of_le hℓ.one_lt (Nat.le_mul_of_pos_right _ hℓ'.pos)
    · exact (Nat.squarefree_mul ((Nat.coprime_primes hℓ hℓ').2 hne)).2
        ⟨hℓ.prime.squarefree, hℓ'.prime.squarefree⟩
end Nikodym
