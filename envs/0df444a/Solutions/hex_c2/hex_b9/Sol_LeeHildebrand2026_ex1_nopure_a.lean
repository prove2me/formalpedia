-- Prove2me | solution 1 for LeeHildebrand2026.ex1_nopure_a
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T09:24:29.769005+00:00
-- url     : https://prove2.me/submissions/b66d8d6c-1eb5-4bd6-9c0d-3c3ca1299aaa

import Definitions.hex_cc.hex_ca.Def_LeeHildebrand2026_Defs
import Mathlib
open LeeHildebrand2026

open Finset

theorem solution :
    (∀ y : Fin 4 → ℝ, IsMixed y → SupportedOn y {2, 3} →
      ∀ i, i ∉ ({2, 3} : Finset (Fin 4)) → ∃ s ∈ ({2, 3} : Finset (Fin 4)),
        rowPay ex1A i y < rowPay ex1A s y) ∧
    (∀ x : Fin 4 → ℝ, IsMixed x → SupportedOn x {2, 3} →
      ∀ j, j ∉ ({2, 3} : Finset (Fin 4)) → ∃ s ∈ ({2, 3} : Finset (Fin 4)),
        rowPay (fun j i => ex1B i j) j x < rowPay (fun j i => ex1B i j) s x) := by
  refine ⟨fun y hy hs i hi => ⟨3, by decide, ?_⟩, fun x hx hs j hj => ⟨2, by decide, ?_⟩⟩
  · have h0 := hs 0 (by decide); have h1 := hs 1 (by decide)
    have hsum := hy.2; have n2 := hy.1 2; have n3 := hy.1 3
    simp [Fin.sum_univ_four, h0, h1] at hsum
    fin_cases i
    · simp [rowPay, ex1A, Fin.sum_univ_four, h0, h1]; linarith
    · simp [rowPay, ex1A, Fin.sum_univ_four, h0, h1]; linarith
    · exact absurd (by decide) hi
    · exact absurd (by decide) hi
  · have h0 := hs 0 (by decide); have h1 := hs 1 (by decide)
    have hsum := hx.2; have n2 := hx.1 2; have n3 := hx.1 3
    simp [Fin.sum_univ_four, h0, h1] at hsum
    fin_cases j
    · simp [rowPay, ex1B, Fin.sum_univ_four, h0, h1]; linarith
    · simp [rowPay, ex1B, Fin.sum_univ_four, h0, h1]; linarith
    · exact absurd (by decide) hj
    · exact absurd (by decide) hj


