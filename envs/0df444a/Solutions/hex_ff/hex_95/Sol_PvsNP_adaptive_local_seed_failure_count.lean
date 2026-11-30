-- Prove2me | solution 1 for PvsNP.adaptive_local_seed_failure_count
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T20:15:12.616385+00:00
-- url     : https://prove2.me/submissions/22d92dab-07cd-40b0-8deb-64e2fd90fb84

import Mathlib

set_option autoImplicit false

theorem solution {Past Seed Future : Type*}
    [Fintype Past] [Fintype Seed] [Fintype Future] [DecidableEq Seed]
    (bad : Past → Finset Seed) (cap : ℕ) (bounded : ∀ past, (bad past).card ≤ cap) :
    (Finset.univ.filter (fun x : Past × Seed × Future => x.2.1 ∈ bad x.1)).card ≤
      Fintype.card Past * cap * Fintype.card Future := by
  classical
  let productSet := (Finset.univ.sigma bad) ×ˢ (Finset.univ : Finset Future)
  have bound : (Finset.univ.sigma bad).card ≤ Fintype.card Past * cap := by
    rw [Finset.card_sigma]
    calc
      _ ≤ ∑ _p : Past, cap := Finset.sum_le_sum (fun p _ => bounded p)
      _ = _ := by simp
  have inject :
      (Finset.univ.filter (fun x : Past × Seed × Future => x.2.1 ∈ bad x.1)).card ≤
        productSet.card := by
    apply Finset.card_le_card_of_injOn (fun x => (⟨x.1, x.2.1⟩, x.2.2))
    · intro x member
      exact Finset.mem_product.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp member).2⟩, Finset.mem_univ _⟩
    · rintro ⟨p, s, f⟩ _ ⟨p', s', f'⟩ _ same
      simpa [and_assoc] using same
  have size : productSet.card = (Finset.univ.sigma bad).card * Fintype.card Future := by
    simp [productSet]
  exact inject.trans (size.le.trans (Nat.mul_le_mul_right _ bound))

#print axioms solution
