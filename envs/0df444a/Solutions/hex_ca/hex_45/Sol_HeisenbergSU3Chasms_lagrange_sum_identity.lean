-- Prove2me | solution 1 for HeisenbergSU3Chasms.lagrange_sum_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:04:07.258166+00:00
-- url     : https://prove2.me/submissions/beeadb0c-3809-4a8e-b96b-11dc7a864817

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6
import Theorems.hex_30.hex_8d.Thm_HeisenbergSU3Chasms_sumN_add
import Theorems.hex_eb.hex_04.Thm_HeisenbergSU3Chasms_sumN_const
import Theorems.hex_ac.hex_76.Thm_HeisenbergSU3Chasms_sumN_mul_left

open HeisenbergSU3Chasms

theorem solution (m : Nat) (v : Nat → Rat) :
    sumN m (fun i => sumN m (fun j => (v i - v j) * (v i - v j))) =
    2 * (m : Rat) * sumN m (fun i => v i * v i) - 2 * (sumN m v) * (sumN m v) := by
  have h1 : ∀ i, sumN m (fun j => (v i - v j) * (v i - v j)) =
      (m : Rat) * (v i * v i) - 2 * v i * sumN m v + sumN m (fun j => v j * v j) := by
    intro i
    have hexp : (fun j => (v i - v j) * (v i - v j)) =
        (fun j => (v i * v i + (-2 * v i) * v j) + v j * v j) := by
      funext j; grind
    rw [hexp, sumN_add, sumN_add, sumN_const, sumN_mul_left]
    grind
  have h2 : sumN m (fun i => sumN m (fun j => (v i - v j) * (v i - v j))) =
      sumN m (fun i => ((m : Rat) * (v i * v i) + (-2 * sumN m v) * v i) + sumN m (fun j => v j * v j)) := by
    congr 1; funext i; rw [h1 i]; grind
  rw [h2, sumN_add, sumN_add, sumN_mul_left, sumN_mul_left, sumN_const]
  grind
