-- Prove2me | solution 1 for LabelSymmetricCollision215.Collision.corollary_4_16
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T02:15:11.633638+00:00
-- url     : https://prove2.me/submissions/07991d84-4ae5-4a92-8052-97f1050fd3e5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_cb.hex_b7.Def_LabelSymmetricCollision215_Collision_Tensor
import Theorems.hex_69.hex_27.Thm_LabelSymmetricCollision215_Collision_theorem_4_15

open LabelSymmetricCollision215.Collision

namespace C416

attribute [local instance] Classical.propDecidable

lemma mask_apply {ι : Type} [Fintype ι] (p : ι → Prop) (φ : H ι) (i : ι) :
    (mask p φ) i = if p i then φ i else 0 := by
  simp [mask, mat, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]

lemma mask_normSq {ι : Type} [Fintype ι] (p : ι → Prop) (φ : H ι) :
    ‖mask p φ‖ ^ 2 = ∑ i, if p i then ‖φ i‖ ^ 2 else 0 := by
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  rw [mask_apply]
  split_ifs <;> simp

end C416

open C416 in
/-- Magniez–Zur, Corollary 4.16, PDF 32 / printed 30. -/
theorem solution {M N : ℕ} {W : Type} [Fintype W] [DecidableEq W] [NeZero N]
    (hM : 0 < M) (S : ℝ) (hN : 9 ≤ N) (hS : logTwo N ≤ S)
    (t : ℕ) (ht : (t : ℝ) ≤ Real.sqrt N)
    (φ : H (Reg M N W × DB M N))
    (hcomp : compressedProjection M N W φ = φ)
    (hsupp : SupportedAtMost t φ) (horbit : OrbitBound S φ) :
    (∑ s ∈ Finset.range (t+1), (s : ℝ) *
      ‖freeProjection M N W (occupancyProjection M N W s φ)‖^2) ≤
      min (t : ℝ) (2*S/logTwo N) * ‖φ‖^2 := by
  set B := 2 * S / logTwo N with hB
  have hlog : 0 < logTwo N := by
    unfold logTwo
    apply div_pos
    · apply Real.log_pos
      have : (9 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    · exact Real.log_pos (by norm_num)
  have hB2 : 2 ≤ B := by
    rw [hB, le_div_iff₀ hlog]
    linarith
  have hφ : ∑ s ∈ Finset.range (t+1), ‖occupancyProjection M N W s φ‖^2 ≤ ‖φ‖^2 := by
    simp only [occupancyProjection]
    simp_rw [mask_normSq]
    rw [Finset.sum_comm, EuclideanSpace.norm_sq_eq]
    apply Finset.sum_le_sum
    intro a _
    rw [Finset.sum_ite_eq]
    split_ifs
    · exact le_refl _
    · positivity
  have hterm : ∀ s ∈ Finset.range (t+1),
      (s : ℝ) * ‖freeProjection M N W (occupancyProjection M N W s φ)‖^2 ≤
        min (t : ℝ) B * ‖occupancyProjection M N W s φ‖^2 := by
    intro s hs
    have hst : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have h415 := theorem_4_15 hM S hN hS t ht φ hcomp hsupp horbit s hst
    have hP0 : 0 ≤ ‖occupancyProjection M N W s φ‖^2 := by positivity
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    split_ifs at h415 with hsB
    · have hmin : (s : ℝ) ≤ min (t : ℝ) B := le_min (by exact_mod_cast hst) hsB
      calc (s : ℝ) * ‖freeProjection M N W (occupancyProjection M N W s φ)‖^2
          ≤ s * ‖occupancyProjection M N W s φ‖^2 := mul_le_mul_of_nonneg_left h415 hs0
        _ ≤ min (t : ℝ) B * ‖occupancyProjection M N W s φ‖^2 :=
          mul_le_mul_of_nonneg_right hmin hP0
    · push_neg at hsB
      have hs2 : (2 : ℝ) < s := lt_of_le_of_lt hB2 hsB
      have ht2 : (2 : ℝ) ≤ t := le_trans hs2.le (by exact_mod_cast hst)
      have hsN : (s : ℝ) ^ 2 ≤ N := by
        have h1 : (s : ℝ) ≤ Real.sqrt N := le_trans (by exact_mod_cast hst) ht
        calc (s : ℝ) ^ 2 ≤ (Real.sqrt N) ^ 2 := pow_le_pow_left₀ hs0 h1 2
          _ = N := Real.sq_sqrt (Nat.cast_nonneg N)
      have hNpos : (0 : ℝ) < N := by
        have : (9 : ℝ) ≤ N := by exact_mod_cast hN
        linarith
      have hfac : (s : ℝ) * ((2 * (s : ℝ) - 2) / N) ≤ 2 := by
        rw [mul_div_assoc', div_le_iff₀ hNpos]
        nlinarith
      have hmin : (s : ℝ) * ((2 * (s : ℝ) - 2) / N) ≤ min (t : ℝ) B :=
        le_min (by linarith) (by linarith)
      calc (s : ℝ) * ‖freeProjection M N W (occupancyProjection M N W s φ)‖^2
          ≤ s * ((2 * (s : ℝ) - 2) / N * ‖occupancyProjection M N W s φ‖^2) :=
            mul_le_mul_of_nonneg_left h415 hs0
        _ = (s * ((2 * (s : ℝ) - 2) / N)) * ‖occupancyProjection M N W s φ‖^2 := by ring
        _ ≤ min (t : ℝ) B * ‖occupancyProjection M N W s φ‖^2 :=
          mul_le_mul_of_nonneg_right hmin hP0
  calc (∑ s ∈ Finset.range (t+1), (s : ℝ) *
        ‖freeProjection M N W (occupancyProjection M N W s φ)‖^2)
      ≤ ∑ s ∈ Finset.range (t+1), min (t : ℝ) B * ‖occupancyProjection M N W s φ‖^2 :=
        Finset.sum_le_sum hterm
    _ = min (t : ℝ) B * ∑ s ∈ Finset.range (t+1), ‖occupancyProjection M N W s φ‖^2 := by
        rw [Finset.mul_sum]
    _ ≤ min (t : ℝ) B * ‖φ‖^2 :=
        mul_le_mul_of_nonneg_left hφ (le_min (Nat.cast_nonneg t) (by linarith))
