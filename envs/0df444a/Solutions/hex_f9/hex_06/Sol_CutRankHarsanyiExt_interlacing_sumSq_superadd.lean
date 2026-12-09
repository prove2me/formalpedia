-- Prove2me | solution 1 for CutRankHarsanyiExt.interlacing_sumSq_superadd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:00:41.193115+00:00
-- url     : https://prove2.me/submissions/820c68c3-89c3-4136-aacb-944f09f391cf

import Definitions.hex_eb.hex_cb.Def_CutRankHarsanyiExt_94TSDS

open CutRankHarsanyiExt CutRankHarsanyiExt.ZPhi

theorem solution :
    ∀ p q : List Int, Dom p q → AllNonneg q →
      sumSq q + sumSq (subList p q) ≤ sumSq p
  | [], [], _, _ => Int.le_refl 0
  | a :: as, b :: bs, ⟨hab, hdom⟩, ⟨hb, hbs⟩ => by
      have ih := solution as bs hdom hbs
      have hcross : 0 ≤ b * (a - b) := Int.mul_nonneg hb (by omega)
      have hsq : b * b + (a - b) * (a - b) + 2 * (b * (a - b)) = a * a := by
        have h1 : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
          omega
        have h2 : b * (a - b) = a * b - b * b := by
          rw [Int.mul_sub, Int.mul_comm b a]
        rw [h1, h2]
        omega
      simp only [subList, sumSq]
      omega
  | [], _ :: _, h, _ => False.elim h
  | _ :: _, [], h, _ => False.elim h
