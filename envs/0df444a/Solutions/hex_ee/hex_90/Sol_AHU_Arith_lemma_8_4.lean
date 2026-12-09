-- Prove2me | solution 1 for AHU.Arith.lemma_8_4
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-09T06:13:20.590738+00:00
-- url     : https://prove2.me/submissions/b1d13b83-f754-4697-9959-cb8ac5a4036a

import Mathlib
import Definitions.hex_fe.hex_88.Def_AHU_Arith_remSeq
import Definitions.hex_96.hex_40.Def_AHU_Arith_bezX

open AHU.Arith

theorem solution {R : Type*} [EuclideanDomain R] (a₀ a₁ : R) (i : ℕ)
    (hi : ∀ j : ℕ, 1 ≤ j → j < i → remSeq a₀ a₁ j ≠ 0) :
    a₀ * bezX a₀ a₁ i + a₁ * bezY a₀ a₁ i = remSeq a₀ a₁ i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => simp [bezX, bezY, remSeq]
    | 1 => simp [bezX, bezY, remSeq]
    | n + 2 =>
      have h₀ := ih n (by omega) (fun j hj hj' => hi j hj (by omega))
      have h₁ := ih (n + 1) (by omega) (fun j hj hj' => hi j hj (by omega))
      have hn : remSeq a₀ a₁ (n + 1) ≠ 0 := hi (n + 1) (by omega) (by omega)
      rw [bezX, bezY, remSeq, if_neg hn]
      calc
        _ = (a₀ * bezX a₀ a₁ n + a₁ * bezY a₀ a₁ n) -
            (remSeq a₀ a₁ n / remSeq a₀ a₁ (n + 1)) *
              (a₀ * bezX a₀ a₁ (n + 1) + a₁ * bezY a₀ a₁ (n + 1)) := by ring
        _ = _ := by
          rw [h₀, h₁]
          exact (eq_sub_of_add_eq (EuclideanDomain.mod_add_div' _ _)).symm
