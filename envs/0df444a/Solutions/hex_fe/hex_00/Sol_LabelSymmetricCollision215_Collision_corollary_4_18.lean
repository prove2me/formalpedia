-- Prove2me | solution 1 for LabelSymmetricCollision215.Collision.corollary_4_18
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:38:15.387957+00:00
-- url     : https://prove2.me/submissions/c906e223-b7ac-49c4-9d93-d0957d056271
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_cb.hex_b7.Def_LabelSymmetricCollision215_Collision_Tensor
import Theorems.hex_55.hex_a0.Thm_LabelSymmetricCollision215_Collision_lemma_3_6
import Theorems.hex_d4.hex_fb.Thm_LabelSymmetricCollision215_Collision_lemma_4_17

open LabelSymmetricCollision215.Collision

/-- The elementary estimate `(4T√m/√N + √(2/N))² ≤ 36 T² m / N` for `T ≥ 1`, `m ≥ 1`. -/
lemma cor418_arith (T N m : ℝ) (hT : 1 ≤ T) (hN : 0 < N) (hm : 1 ≤ m) :
    (4 * T / Real.sqrt N * Real.sqrt m + Real.sqrt (2 / N)) ^ 2 ≤ 36 * T ^ 2 / N * m := by
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have hsm : 1 ≤ Real.sqrt m := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hm
  have hr : Real.sqrt (2 / N) = Real.sqrt 2 / Real.sqrt N := Real.sqrt_div (by norm_num) N
  have h2 : Real.sqrt 2 ≤ 2 := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h4]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hsum : 4 * T / Real.sqrt N * Real.sqrt m + Real.sqrt 2 / Real.sqrt N =
      (4 * T * Real.sqrt m + Real.sqrt 2) / Real.sqrt N := by
    field_simp
  have key : 4 * T / Real.sqrt N * Real.sqrt m + Real.sqrt (2 / N) ≤
      6 * T * Real.sqrt m / Real.sqrt N := by
    rw [hr, hsum]
    apply div_le_div_of_nonneg_right _ hs.le
    nlinarith
  have hpos : 0 ≤ 4 * T / Real.sqrt N * Real.sqrt m + Real.sqrt (2 / N) := by positivity
  calc (4 * T / Real.sqrt N * Real.sqrt m + Real.sqrt (2 / N)) ^ 2
      ≤ (6 * T * Real.sqrt m / Real.sqrt N) ^ 2 := pow_le_pow_left₀ hpos key 2
    _ = 36 * T ^ 2 / N * m := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hN.le]
        ring

/-- Magniez–Zur, Corollary 4.18, PDF 34 / printed 32. -/
theorem solution {M N T : ℕ} {W : Type} [Fintype W] [DecidableEq W] [NeZero N]
    (hM : 0 < M) (A : Alg M N T W) (S : ℝ) (hspace : UsesSpace M N W S)
    (hN : 9 ≤ N) (hS : logTwo N ≤ S) (hsym : LabelSymmetric A) (out : Reg M N W → Output M N) :
    success A out ≤ (4*T/Real.sqrt N * Real.sqrt (min (T : ℝ) (2*S/logTwo N)) +
      Real.sqrt (2/(N : ℝ)))^2 ∧
    (1 ≤ T → success A out ≤ 36*(T : ℝ)^2/N * min (T : ℝ) (2*S/logTwo N)) := by
  have h36 := lemma_3_6 hM A out
  have h417 := lemma_4_17 hM A S hspace hN hS hsym
  have hp0 : 0 ≤ progress A (Fin.last T) := norm_nonneg _
  have hr0 : 0 ≤ Real.sqrt (2 / (N : ℝ)) := Real.sqrt_nonneg _
  have h1 : success A out ≤ (4*T/Real.sqrt N * Real.sqrt (min (T : ℝ) (2*S/logTwo N)) +
      Real.sqrt (2/(N : ℝ)))^2 := by
    refine le_trans h36 ?_
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  refine ⟨h1, fun hT => le_trans h1 ?_⟩
  have hN9 : (9 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hL : 0 < logTwo N := by
    unfold logTwo
    exact div_pos (Real.log_pos (by linarith)) (Real.log_pos (by norm_num))
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hm1 : 1 ≤ min (T : ℝ) (2*S/logTwo N) := by
    apply le_min hT1
    rw [le_div_iff₀ hL]
    linarith
  exact cor418_arith (T : ℝ) (N : ℝ) _ hT1 hNpos hm1
