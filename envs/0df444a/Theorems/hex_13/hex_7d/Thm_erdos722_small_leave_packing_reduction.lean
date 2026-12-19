-- Prove2me | Theorems.hex_13.hex_7d.Thm_erdos722_small_leave_packing_reduction
-- name    : erdos722_small_leave_packing_reduction
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-19T13:24:13.940639+00:00
-- url     : https://prove2.me/theorems/137d8fa8-0f18-504a-86b1-3634704c1022
-- title:
--   Small-leave-component packing reduction for Erdos 722 (designs)
-- statement:
--   Reduces existence of r-(n,k,1) designs to Steiner triple systems and packings whose uncovered leave components have at most choose(k,r) edges.

import Mathlib

open Filter Finset

theorem erdos722_small_leave_packing_reduction
    (htriple : ∀ᶠ n : ℕ in atTop, n % 6 = 1 ∨ n % 6 = 3 →
      ∃ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card = 3) ∧ ∀ S : Finset (Fin n), S.card = 2 → ∃! e, e ∈ H ∧ S ⊆ e)
    (hpack : ∀ r k : ℕ, 2 ≤ r → r < k → 4 ≤ k → ∀ᶠ n : ℕ in atTop,
      (∀ i < r, (k - i).choose (r - i) ∣ (n - i).choose (r - i)) →
      ∃ (P : Finset (Finset (Fin n))) (C : Finset (Finset (Finset (Fin n)))),
        (∀ e ∈ P, e.card = k) ∧
        (P : Set (Finset (Fin n))).PairwiseDisjoint (fun B ↦ B.powersetCard r) ∧
        (univ : Finset (Fin n)).powersetCard r \ P.biUnion (fun B ↦ B.powersetCard r) =
          C.biUnion id ∧
        (∀ L ∈ C, L.Nonempty ∧ L.card ≤ k.choose r) ∧
        (C : Set (Finset (Finset (Fin n)))).PairwiseDisjoint (fun L ↦ L.biUnion id)) :
    ∀ r k : ℕ, 1 ≤ r → r < k → ∀ᶠ n : ℕ in atTop,
      (∀ i < r, (k - i).choose (r - i) ∣ (n - i).choose (r - i)) →
        ∃ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card = k) ∧ ∀ S : Finset (Fin n), S.card = r → ∃! e, e ∈ H ∧ S ⊆ e := by sorry
