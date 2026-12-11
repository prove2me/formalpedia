-- Prove2me | solution 1 for Airr_9EWV0P.Width3TowardsThird.thm34_bernstein_pos_comb
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:31:30.924633+00:00
-- url     : https://prove2.me/submissions/73b6954c-96cc-4f54-b092-c092242ea5e5

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P
import Theorems.hex_40.hex_52.Thm_Airr_9EWV0P_Width3TowardsThird_fold_shift_add
import Theorems.hex_b7.hex_0f.Thm_Airr_9EWV0P_Width3TowardsThird_fold_zip_nonneg

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem solution : ∀ (ws cs : List Int),
    (∀ w ∈ ws, 0 ≤ w) →
    (∀ c ∈ cs, 0 < c) →
    (0 < ws.foldl (· + ·) 0) →
    ws.length = cs.length →
    0 < (List.zipWith (· * ·) ws cs).foldl (· + ·) 0 := by
  intro ws
  induction ws with
  | nil =>
    intro cs _ _ hsum _
    simp [List.foldl] at hsum
  | cons w ws' ih =>
    intro cs hw hc hsum hlen
    cases cs with
    | nil => simp at hlen
    | cons c cs' =>
      have hw0 : 0 ≤ w := hw w (by simp)
      have hc0 : 0 < c := hc c (by simp)
      have hws' : ∀ x ∈ ws', 0 ≤ x := fun x hx => hw x (by simp [hx])
      have hcs' : ∀ x ∈ cs', 0 < x := fun x hx => hc x (by simp [hx])
      have hlen' : ws'.length = cs'.length := by simpa using hlen
      simp only [List.zipWith, List.foldl]
      rw [fold_shift_add, Int.zero_add]
      have hsum' : 0 < w + ws'.foldl (· + ·) 0 := by
        simp only [List.foldl] at hsum
        rw [fold_shift_add, Int.zero_add] at hsum
        exact hsum
      have htail_nn : 0 ≤ (List.zipWith (· * ·) ws' cs').foldl (· + ·) 0 :=
        fold_zip_nonneg ws' cs' hws' (fun x hx => Int.le_of_lt (hcs' x hx))
      by_cases hwpos : 0 < w
      · have hwc : 0 < w * c := Int.mul_pos hwpos hc0
        omega
      · have hwz : w = 0 := by omega
        have hws_pos : 0 < ws'.foldl (· + ·) 0 := by omega
        have hrec := ih cs' hws' hcs' hws_pos hlen'
        rw [hwz, Int.zero_mul, Int.zero_add]; exact hrec
