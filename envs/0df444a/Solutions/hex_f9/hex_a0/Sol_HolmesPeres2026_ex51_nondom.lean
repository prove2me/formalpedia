-- Prove2me | solution 1 for HolmesPeres2026.ex51_nondom
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T04:13:01.656464+00:00
-- url     : https://prove2.me/submissions/ce95e48b-ee29-4770-8119-b8b1c1b574d3

import Definitions.hex_79.hex_6c.Def_HolmesPeres2026_Defs
import Mathlib

open HolmesPeres2026

namespace HPAux_ex51_nondom

theorem tail_formula (q : ℝ) : coverTail (lazy alt q) 0 ![3, 1] 3 = 1 - q + q ^ 3 := by
  unfold coverTail
  have hset : (Finset.univ.filter
      (fun ω : Fin (3 + 1) → Fin 2 => ω 0 = 0 ∧ ¬ Covered ![3, 1] ω)) =
      {![0, 0, 0, 0], ![0, 0, 1, 1], ![0, 1, 0, 1], ![0, 1, 1, 0], ![0, 1, 1, 1]} := by
    decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [pathWeight, Fin.prod_univ_succ, lazy, alt]
  ring


end HPAux_ex51_nondom

open HPAux_ex51_nondom

theorem solution (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    coverTail (lazy alt 1) 0 ![3, 1] 3 = 1 ∧
      coverTail (lazy alt q) 0 ![3, 1] 3 < coverTail (lazy alt 1) 0 ![3, 1] 3 := by
  rw [tail_formula, tail_formula]
  refine ⟨by norm_num, ?_⟩
  have h : q ^ 3 < q := by
    have h2 : q ^ 2 < 1 := by nlinarith
    nlinarith
  linarith
