-- Prove2me | solution 1 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.telescoping_aux
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:46:41.850953+00:00
-- url     : https://prove2.me/submissions/b5ec6baf-8b42-452b-a497-b09ecb5f1089

import Mathlib
theorem solution
    (F1 : Int → Int) (F2 : Int → Prop) (A_min S : Int)
    (hmono : ∀ x y, x ≤ y → F1 x ≤ F1 y)
    (hconc : ∀ B1 B2 B, B1 ≤ B → B ≤ B2 → F2 B1 → F2 B2 → F2 B)
    (g : Nat → Int)
    (hg : ∀ k, g k ≤ g (k + 1)) :
    ∀ (K : Nat) (A : Int),
      A_min ≤ A → A ≤ g K → F1 A ≤ 0 →
      (A_min ≤ g 0 → F2 (S - g 0)) →
      (A_min ≤ g K → F2 (S - A_min)) →
      (∀ k, k < K → A_min ≤ g (k + 1) → F1 (g k) ≤ 0 → F2 (S - g (k + 1))) →
      F2 (S - A) := by
  intro K
  induction K with
  | zero =>
    intro A h1 h2 h3 h4 h5 h6
    exact hconc _ _ _ (by omega) (by omega) (h4 (le_trans h1 h2)) (h5 (le_trans h1 h2))
  | succ K ih =>
    intro A h1 h2 h3 h4 h5 h6
    have hK1 : A_min ≤ g K → F2 (S - A_min) := fun h => h5 (le_trans h (hg K))
    by_cases hc : A ≤ g K
    · exact ih A h1 hc h3 h4 hK1 (fun k hk => h6 k (Nat.lt_succ_of_lt hk))
    · have hlt : g K ≤ A := by omega
      have hF : F1 (g K) ≤ 0 := le_trans (hmono _ _ hlt) h3
      exact hconc _ _ _ (by omega) (by omega) (h6 K (Nat.lt_succ_self K) (by omega) hF) (h5 (le_trans h1 h2))
