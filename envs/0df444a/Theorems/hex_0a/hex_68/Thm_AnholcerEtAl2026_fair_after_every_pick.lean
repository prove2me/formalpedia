-- Prove2me | Theorems.hex_0a.hex_68.Thm_AnholcerEtAl2026_fair_after_every_pick
-- name    : AnholcerEtAl2026.fair_after_every_pick
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T13:33:10.192182+00:00
-- url     : https://prove2.me/theorems/0a68dc56-0f66-5f73-8679-71921d33d547
-- title:
--   Theorem 3.2: fair after every pick
-- statement:
--   A two-agent word has all prefixes universal iff it is a prefix of a concatenation of $ABBA$ and $BAAB$; an infinite word has all prefixes universal iff every aligned block of four letters is $ABBA$ or $BAAB$; there are exactly $2^{\lceil m/4\rceil}$ such words of length $m$; every prefix of the Thue-Morse word is universal; and complete concatenations are envy-free for every profile.
-- source:
--   M. Anholcer, M. Bartkowiak, B. Bosek, J. Grytczuk, How long can a draft be fair? Picking orders that guarantee EFX for every Borda profile, arXiv:2611.41596v1 (2026), Theorem 3.2

import Definitions.hex_77.hex_8f.Def_AnholcerEtAl2026_Defs
import Mathlib

namespace AnholcerEtAl2026
open Finset

theorem fair_after_every_pick :
    (∀ w : List (Fin 2), (∀ k ≤ w.length, Universal ⊤ (w.take k)) ↔
      ∃ bs : List (List (Fin 2)), (∀ b ∈ bs, b = [0, 1, 1, 0] ∨ b = [1, 0, 0, 1]) ∧
        w <+: bs.flatten) ∧
    (∀ f : ℕ → Fin 2, (∀ m, Universal ⊤ (List.ofFn fun t : Fin m => f t)) ↔
      ∀ k, [f (4 * k), f (4 * k + 1), f (4 * k + 2), f (4 * k + 3)] = [0, 1, 1, 0] ∨
        [f (4 * k), f (4 * k + 1), f (4 * k + 2), f (4 * k + 3)] = [1, 0, 0, 1]) ∧
    (∀ m, Nat.card {f : Fin m → Fin 2 // ∀ k ≤ m, Universal ⊤ ((List.ofFn f).take k)} =
      2 ^ ((m + 3) / 4)) ∧
    (∀ m, Universal ⊤ (List.ofFn fun t : Fin m => thueMorse t)) ∧
    (∀ bs : List (List (Fin 2)), (∀ b ∈ bs, b = [0, 1, 1, 0] ∨ b = [1, 0, 0, 1]) →
      ∀ σ : Fin 2 → Equiv.Perm (Fin bs.flatten.length), ∀ i j : Fin 2, i ≠ j →
        worth σ i (bundle σ (turnFn bs.flatten) j) ≤
          worth σ i (bundle σ (turnFn bs.flatten) i)) := by sorry

end AnholcerEtAl2026
