-- Prove2me | solution 1 for HeisenbergSU3Chasms.heisenberg_S_plus_laplacian_psd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:04:56.973056+00:00
-- url     : https://prove2.me/submissions/a48622f6-0958-46be-80f4-b48ea8921b6f

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6
import Theorems.hex_ad.hex_c0.Thm_HeisenbergSU3Chasms_rat_mul_nonneg
import Theorems.hex_29.hex_18.Thm_HeisenbergSU3Chasms_rat_sq_nonneg
import Theorems.hex_30.hex_8d.Thm_HeisenbergSU3Chasms_sumN_add
import Theorems.hex_d7.hex_54.Thm_HeisenbergSU3Chasms_sumN_double_nonneg
import Theorems.hex_90.hex_25.Thm_HeisenbergSU3Chasms_sumN_double_swap
import Theorems.hex_ac.hex_76.Thm_HeisenbergSU3Chasms_sumN_mul_left

open HeisenbergSU3Chasms

theorem solution (m : Nat) (w : Nat → Nat → Rat) (v : Nat → Rat)
    (hsym : ∀ i j, w i j = w j i) (hnonneg : ∀ i j, 0 ≤ w i j) :
    0 ≤ sumN m (fun i => sumN m (fun j => w i j) * (v i * v i)) -
        sumN m (fun i => sumN m (fun j => w i j * v i * v j)) := by
  have hA : sumN m (fun i => sumN m (fun j => w i j) * (v i * v i)) =
            sumN m (fun i => sumN m (fun j => w i j * (v i * v i))) := by
    congr 1; funext i
    have := sumN_mul_left m (v i * v i) (fun j => w i j)
    have heq : (fun j => v i * v i * w i j) = (fun j => w i j * (v i * v i)) := by funext j; grind
    rw [heq] at this; grind
  have hB : sumN m (fun i => sumN m (fun j => w i j * (v j * v j))) =
            sumN m (fun i => sumN m (fun j => w i j * (v i * v i))) := by
    rw [sumN_double_swap m (fun i j => w i j * (v j * v j))]
    congr 1; funext i; congr 1; funext j; rw [hsym j i]
  have hsq : sumN m (fun i => sumN m (fun j => w i j * ((v i - v j) * (v i - v j)))) =
      2 * (sumN m (fun i => sumN m (fun j => w i j * (v i * v i))) -
           sumN m (fun i => sumN m (fun j => w i j * v i * v j))) := by
    have hstep : ∀ i, sumN m (fun j => w i j * ((v i - v j) * (v i - v j))) =
        sumN m (fun j => w i j * (v i * v i)) - 2 * sumN m (fun j => w i j * v i * v j) +
        sumN m (fun j => w i j * (v j * v j)) := by
      intro i
      have hexp : (fun j => w i j * ((v i - v j) * (v i - v j))) =
          (fun j => (w i j * (v i * v i) + (-2) * (w i j * v i * v j)) + w i j * (v j * v j)) := by
        funext j; grind
      rw [hexp, sumN_add, sumN_add, sumN_mul_left]; grind
    have hall : sumN m (fun i => sumN m (fun j => w i j * ((v i - v j) * (v i - v j)))) =
        sumN m (fun i => (sumN m (fun j => w i j * (v i * v i)) +
          (-2) * sumN m (fun j => w i j * v i * v j)) + sumN m (fun j => w i j * (v j * v j))) := by
      congr 1; funext i; rw [hstep i]; grind
    rw [hall, sumN_add, sumN_add, sumN_mul_left, hB]
    grind
  have hpos : 0 ≤ sumN m (fun i => sumN m (fun j => w i j * ((v i - v j) * (v i - v j)))) :=
    sumN_double_nonneg m _ (fun i j _ _ => rat_mul_nonneg (hnonneg i j) (rat_sq_nonneg (v i - v j)))
  rw [hA]
  grind
