-- Prove2me | solution 1 for ssc_d1_packing_collisions
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:35.333248+00:00
-- url     : https://prove2.me/submissions/a06424c5-46e3-46cb-bd37-9816d14484fb

import Theorems.hex_5d.hex_a4.Thm_ssc_d1_packing_greedy
import Mathlib.Tactic.Linarith


theorem solution {l r e : ℕ} (ends : Fin e → Fin l × Fin r) (k Δ : ℕ) (hk : 0 < k)
    (leftDegree : ∀ v, (Finset.univ.filter (fun i => (ends i).1 = v)).card ≤ Δ)
    (rightDegree : ∀ v, (Finset.univ.filter (fun i => (ends i).2 = v)).card ≤ Δ) :
    (k*k)*Ssc.D1.collisions ends (Ssc.D1.greedyColoring ends k hk) ≤ e^2+(k*k)*(2*e*Δ) := by
  classical
  refine (ssc_d1_packing_greedy ends k hk).trans ?_
  let same := fun i j : Fin e => (ends j).1 = (ends i).1 ∨ (ends j).2 = (ends i).2
  have degree (i : Fin e) : (Finset.univ.filter (same i)).card ≤ 2*Δ := by
    dsimp [same]
    rw [Finset.filter_or]
    exact (Finset.card_union_le ..).trans (by linarith [leftDegree (ends i).1, rightDegree (ends i).2])
  let L : Fin l → Option (Fin k) := fun _ => none
  let R : Fin r → Option (Fin k) := fun _ => none
  have pair (i j : Fin e) : Ssc.D1.agreeScore L (ends i).1 (ends j).1 *
      Ssc.D1.agreeScore R (ends i).2 (ends j).2 ≤ 1 + (if same i j then k*k else 0) := by
    by_cases hl : (ends j).1=(ends i).1 <;> by_cases hr : (ends j).2=(ends i).2 <;>
      simp_all [same, Ssc.D1.agreeScore, L, R, eq_comm] <;> nlinarith
  have byRow (i : Fin e) : Finset.univ.sum (fun j =>
      Ssc.D1.agreeScore L (ends i).1 (ends j).1 * Ssc.D1.agreeScore R (ends i).2 (ends j).2) ≤
        e+(2*Δ)*(k*k) := by
    refine (Finset.sum_le_sum (fun j _ => pair i j)).trans ?_
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    apply Nat.add_le_add_left
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ (degree i)
  calc
    _ ≤ Finset.univ.sum (fun _ : Fin e => e+(2*Δ)*(k*k)) := Finset.sum_le_sum (fun i _ => byRow i)
    _ = _ := by simp [nsmul_eq_mul]; ring
