-- Prove2me | solution 1 for Antihydra.tail_odd_run_endpoint_nonnegative
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @sammas24
-- created : 2026-11-28T16:07:24.143813+00:00
-- url     : https://prove2.me/submissions/1c2480a4-15e4-4ced-a425-913a0d76c893
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_7b.hex_6c.Thm_Antihydra_twoOrder_dvd_iff
import Theorems.hex_de.hex_43.Thm_Antihydra_odd_run_counter_exact
import Theorems.hex_d9.hex_49.Thm_Antihydra_tail_dyadic_avoidance

set_option autoImplicit false

theorem solution
    (a : Nat → Nat) (b : Nat → Int)
    (a_ini : a 0 = 8)
    (a_rec : ∀ n, a (n + 1) = (3 * a n) / 2)
    (b_ini : b 0 = 0)
    (b_rec : ∀ n, b (n + 1) = if a n % 2 = 0 then b n + 2 else b n - 1) :
    ∀ n, a n % 4 = 2 → 0 ≤ b n →
      100000 < n + 1 + Antihydra.twoOrder ((3 * a n) / 2 - 1) →
      0 ≤ b (n + 1 + Antihydra.twoOrder ((3 * a n) / 2 - 1)) := by
  have ha : ∀ n, 2 ≤ a n := by
    intro n
    induction n with
    | zero => omega
    | succ n ih => have := a_rec n; omega
  intro n hr hb ht
  have he : a n % 2 = 0 := by omega
  have hp : 0 < 3 * a n - 2 := by have := ha n; omega
  have hz : 3 * a n - 2 ≠ 0 := by omega
  have hm : (3 * a n - 2) % 2 = 0 := by omega
  have hd : (3 * a n - 2) / 2 = (3 * a n) / 2 - 1 := by omega
  have hv : Antihydra.twoOrder (3 * a n - 2) =
      Antihydra.twoOrder ((3 * a n) / 2 - 1) + 1 := by
    rw [Antihydra.twoOrder]
    simp only [hz, if_false, hm, if_true, hd]
  have hav := Antihydra.tail_dyadic_avoidance a b a_ini a_rec b_ini b_rec n hr hb ht
  have hcast := Int.toNat_of_nonneg hb
  have hcounter := Antihydra.odd_run_counter_exact a b ha a_rec b_rec (n + 1)
  rw [a_rec n, b_rec n, if_pos he] at hcounter
  have hcriterion :
      b (n + 1 + Antihydra.twoOrder ((3 * a n) / 2 - 1)) < 0 ↔
        2 ^ ((b n).toNat + 4) ∣ 3 * a n - 2 := by
    rw [Antihydra.twoOrder_dvd_iff (3 * a n - 2) hp ((b n).toNat + 4)]
    constructor <;> intro h <;> omega
  by_cases hsafe : 0 ≤ b (n + 1 + Antihydra.twoOrder ((3 * a n) / 2 - 1))
  · exact hsafe
  · exact False.elim (hav (hcriterion.mp (by omega)))
