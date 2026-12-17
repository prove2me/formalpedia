-- Prove2me | solution 1 for Han2026Stern.sternLike_rec
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T08:11:57.067228+00:00
-- url     : https://prove2.me/submissions/a26672c9-54e7-4ee3-b7e6-c1b0c993fdbf

import Mathlib
import Definitions.hex_84.hex_07.Def_Han2026Stern_Defs
set_option autoImplicit false

set_option autoImplicit false

open Han2026Stern Polynomial

namespace Han2026Stern

lemma sternLikeAux_stable : ∀ (f g n : ℕ), n < f → n < g → sternLikeAux f n = sternLikeAux g n := by
  intro f
  induction f with
  | zero => intro g n h; omega
  | succ f ih =>
    intro g n hf hg
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    match n, hf, hg with
    | 0, _, _ => rfl
    | m + 1, hf, hg =>
      simp only [sternLikeAux]
      rw [ih g ((m + 1) / 2) (by omega) (by omega), ih g ((m + 1 - 2) / 2) (by omega) (by omega),
        ih g ((m + 1 - 3) / 2) (by omega) (by omega)]

lemma sternLike_eq_aux (f n : ℕ) (h : n < f) : sternLike n = sternLikeAux f n :=
  sternLikeAux_stable (n + 1) f n (by omega) h

theorem sternLike_rec_arch :
    sternLike 0 = 1 ∧ ∀ n : ℕ, 1 ≤ n → sternLike n =
      (if n % 2 = 0 then sternLike (n / 2) else 0)
      - (if 2 ≤ n ∧ n % 2 = 0 then sternLike ((n - 2) / 2) else 0)
      - 2 * (if 3 ≤ n ∧ (n - 3) % 2 = 0 then sternLike ((n - 3) / 2) else 0) := by
  refine ⟨rfl, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  show sternLikeAux (m + 1 + 1) (m + 1) = _
  simp only [sternLikeAux]
  rw [← sternLike_eq_aux (m + 1) ((m + 1) / 2) (by omega),
    ← sternLike_eq_aux (m + 1) ((m + 1 - 2) / 2) (by omega),
    ← sternLike_eq_aux (m + 1) ((m + 1 - 3) / 2) (by omega)]

end Han2026Stern

open Polynomial

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Han2026Stern in
theorem solution :
    sternLike 0 = 1 ∧ ∀ n : ℕ, 1 ≤ n → sternLike n =
      (if n % 2 = 0 then sternLike (n / 2) else 0)
      - (if 2 ≤ n ∧ n % 2 = 0 then sternLike ((n - 2) / 2) else 0)
      - 2 * (if 3 ≤ n ∧ (n - 3) % 2 = 0 then sternLike ((n - 3) / 2) else 0) := by
  apply Han2026Stern.sternLike_rec_arch <;> assumption
