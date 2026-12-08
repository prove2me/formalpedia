-- Prove2me | solution 1 for ApproxNashCore.bilinear_payoff_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T20:13:14.639715+00:00
-- url     : https://prove2.me/submissions/6764c473-7094-4128-8f8e-57c23872f9f4

import Definitions.hex_2b.hex_6d.Def_ApproxNashCore_8X7R1F
import Theorems.hex_3e.hex_a7.Thm_ApproxNashCore_best_response_domination
import Theorems.hex_21.hex_0c.Thm_ApproxNashCore_sumFin_le_sumFin
import Theorems.hex_8e.hex_a5.Thm_ApproxNashCore_sumFin_zero

open ApproxNashCore

theorem solution {m n : Nat} (A : Fin m → Fin n → Int)
    (x : Fin m → Int) (y : Fin n → Int) (D1 D2 P : Int)
    (hx : ∀ i, 0 ≤ x i) (hxsum : sumFin x = D1)
    (hy : ∀ j, 0 ≤ y j) (hysum : sumFin y = D2)
    (hA0 : ∀ i j, 0 ≤ A i j) (hAP : ∀ i j, A i j ≤ P) :
    0 ≤ sumFin (fun i => x i * sumFin (fun j => y j * A i j)) ∧
    sumFin (fun i => x i * sumFin (fun j => y j * A i j)) ≤ D1 * (D2 * P) := by
  have hrow_ge : ∀ i, 0 ≤ sumFin (fun j => y j * A i j) := by
    intro i
    rw [← @sumFin_zero n]
    apply sumFin_le_sumFin
    intro j
    exact Int.mul_nonneg (hy j) (hA0 i j)
  have hrow_le : ∀ i, sumFin (fun j => y j * A i j) ≤ D2 * P := by
    intro i
    exact best_response_domination y (fun j => A i j) D2 P hy hysum (hAP i)
  constructor
  · rw [← @sumFin_zero m]
    apply sumFin_le_sumFin
    intro i
    exact Int.mul_nonneg (hx i) (hrow_ge i)
  · exact best_response_domination x (fun i => sumFin (fun j => y j * A i j)) D1 (D2 * P)
      hx hxsum hrow_le
