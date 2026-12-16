-- Prove2me | solution 1 for Nishibuchi2026.S_q_eq
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T22:37:22.526343+00:00
-- url     : https://prove2.me/submissions/0c6b8d78-8720-420f-b21f-80003bd63da2

import Definitions.hex_54.hex_5f.Def_Nishibuchi2026_Defs
import Mathlib
namespace Nishibuchi2026

open Finset

theorem _root_.solution (m : ℕ) (hm : Even m) :
    S (15 * m + 1) = (range m).image (fun j => 3 * m + 2 + 2 * j) ∧
      (S (15 * m + 1)).card = m := by
  have hS : S (15 * m + 1) = (range m).image (fun j => 3 * m + 2 + 2 * j) := by
    obtain ⟨k, rfl⟩ := hm
    ext t
    simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨-, ⟨r, rfl⟩, h1, h2⟩
      exact ⟨r - (3 * k + 1), by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨by omega, ⟨3 * k + 1 + j, by omega⟩, by omega, by omega⟩
  refine ⟨hS, ?_⟩
  rw [hS, Finset.card_image_of_injective _
    (fun a b (h : 3 * m + 2 + 2 * a = 3 * m + 2 + 2 * b) => by omega), Finset.card_range]

end Nishibuchi2026

