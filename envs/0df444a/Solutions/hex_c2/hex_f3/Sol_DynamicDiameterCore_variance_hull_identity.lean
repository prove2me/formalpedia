-- Prove2me | solution 1 for DynamicDiameterCore.variance_hull_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:39:19.752761+00:00
-- url     : https://prove2.me/submissions/a31a866b-05de-4857-ad4d-c2b73cdc7c95

import Definitions.hex_e5.hex_95.Def_DynamicDiameterCore_9X0R7E
import Theorems.hex_c5.hex_ae.Thm_DynamicDiameterCore_sumFin_add
import Theorems.hex_4e.hex_94.Thm_DynamicDiameterCore_sumFin_mul_left
import Theorems.hex_af.hex_66.Thm_DynamicDiameterCore_sumFin_nonneg

open DynamicDiameterCore

theorem solution {n : Nat} (x : Fin n → Int) :
    let S := sumFin x
    sumFin (fun i => ((n : Int) * x i - S) * ((n : Int) * x i - S)) =
      (n : Int) * ((n : Int) * sumFin (fun i => x i * x i) - S * S) ∧
    0 ≤ sumFin (fun i => ((n : Int) * x i - S) * ((n : Int) * x i - S)) := by
  dsimp only
  let S := sumFin x
  have hnn : 0 ≤ sumFin (fun i => ((n : Int) * x i - S) * ((n : Int) * x i - S)) := by
    apply sumFin_nonneg
    intro i
    by_cases h : 0 ≤ (n : Int) * x i - S
    · exact Int.mul_nonneg h h
    · have h2 : 0 ≤ -((n : Int) * x i - S) := by omega
      have h3 := Int.mul_nonneg h2 h2
      rw [Int.neg_mul_neg] at h3
      exact h3
  refine ⟨?_, hnn⟩
  have hconst : ∀ (m : Nat) (c : Int), sumFin (fun _ : Fin m => c) = (m : Int) * c := by
    intro m c
    induction m with
    | zero => unfold sumFin; simp
    | succ m ih =>
      unfold sumFin; dsimp only; rw [ih]
      have hc : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
      rw [hc, Int.add_mul, Int.one_mul]
  have hexp : (fun i : Fin n => ((n : Int) * x i - S) * ((n : Int) * x i - S)) =
      (fun i : Fin n => ((n : Int) * (n : Int)) * (x i * x i) + (-2 * (n : Int) * S) * x i + S * S) := by
    funext i
    have h1 : ((n : Int) * x i - S) * ((n : Int) * x i - S) =
        ((n : Int) * x i) * ((n : Int) * x i) - 2 * (((n : Int) * x i) * S) + S * S := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm S ((n : Int) * x i)]; omega
    have h2 : ((n : Int) * x i) * ((n : Int) * x i) = ((n : Int) * (n : Int)) * (x i * x i) := by
      calc ((n : Int) * x i) * ((n : Int) * x i)
          = (n : Int) * (x i * ((n : Int) * x i)) := Int.mul_assoc _ _ _
        _ = (n : Int) * ((n : Int) * (x i * x i)) := by rw [← Int.mul_assoc (x i) (n : Int) (x i), Int.mul_comm (x i) (n : Int), Int.mul_assoc]
        _ = ((n : Int) * (n : Int)) * (x i * x i) := (Int.mul_assoc _ _ _).symm
    have h3 : (-2 * (n : Int) * S) * x i = -(2 * (((n : Int) * x i) * S)) := by
      have ha : (-2 * (n : Int) * S) * x i = (-2) * (((n : Int) * x i) * S) := by
        calc (-2 * (n : Int) * S) * x i
            = (-2) * ((n : Int) * S * x i) := by rw [Int.mul_assoc (-2), Int.mul_assoc (-2)]
          _ = (-2) * ((n : Int) * (x i * S)) := by rw [Int.mul_assoc (n : Int) S (x i), Int.mul_comm S (x i)]
          _ = (-2) * (((n : Int) * x i) * S) := by rw [← Int.mul_assoc (n : Int) (x i) S]
      rw [ha]; omega
    rw [h1, h2, h3]; omega
  rw [hexp, sumFin_add, sumFin_add, sumFin_mul_left, sumFin_mul_left, hconst n (S * S)]
  have hS : sumFin x = S := rfl
  rw [hS]
  have hr1 : (n : Int) * ((n : Int) * sumFin (fun i => x i * x i) - S * S) =
      ((n : Int) * (n : Int)) * sumFin (fun i => x i * x i) - (n : Int) * (S * S) := by
    rw [Int.mul_sub, ← Int.mul_assoc]
  have hr2 : (-2 * (n : Int) * S) * S = -(2 * ((n : Int) * (S * S))) := by
    have : (-2 * (n : Int) * S) * S = (-2) * ((n : Int) * (S * S)) := by
      rw [Int.mul_assoc (-2), Int.mul_assoc (-2), Int.mul_assoc (n : Int) S S]
    rw [this]; omega
  rw [hr1, hr2]; omega
