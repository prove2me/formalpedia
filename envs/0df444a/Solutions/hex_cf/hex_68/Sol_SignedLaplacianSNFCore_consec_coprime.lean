-- Prove2me | solution 1 for SignedLaplacianSNFCore.consec_coprime
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:20:20.029146+00:00
-- url     : https://prove2.me/submissions/13665039-b50c-43fd-8660-c124d1a564be

theorem solution (k : Nat) (hk : 2 <= k) : Nat.gcd (k - 2) (k - 1) = 1 := by
  have h1 : k - 1 = (k - 2) + 1 := by omega
  rw [h1]
  have h2 : Nat.gcd (k - 2) ((k - 2) + 1) = Nat.gcd (k - 2) 1 := by
    have := Nat.gcd_add_self_right (k - 2) 1
    simp [Nat.add_comm] at this ⊢
  rw [h2, Nat.gcd_one_right]
