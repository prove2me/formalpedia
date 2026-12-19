-- Prove2me | solution 1 for AutobidInapprox.dominated_never_wins_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:24:48.086374+00:00
-- url     : https://prove2.me/submissions/46aed24a-3069-4707-bca0-a3815eb8dba7

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

open AutobidInapprox in
theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (β : ℝ) (i i' : N) (j : S) (hv : 0 ≤ I.val i j)
    (hdom : I.M * I.val i j < (1 - β) * I.val i' j)
    (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x) : x i j = 0 := by
  by_contra hne
  have hpos : 0 < x i j := lt_of_le_of_ne (h.2.1 i j).1 (Ne.symm hne)
  have k := h.2.2.1 i j hpos i'
  have hbid : ∀ p q, I.bid m p q = m p * I.val p q := fun _ _ => rfl
  rw [hbid, hbid] at k
  have hmi := (h.1 i).2
  have hmi' := (h.1 i').1
  have hM1 : 1 ≤ I.M := le_trans (h.1 i).1 (h.1 i).2
  -- m_i v_i ≤ M v_i
  have k1 : m i * I.val i j ≤ I.M * I.val i j := mul_le_mul_of_nonneg_right hmi hv
  -- (1 - β) v_{i'} ≥ 0
  have hnn : 0 ≤ (1 - β) * I.val i' j := by
    have : 0 ≤ I.M * I.val i j := mul_nonneg (by linarith) hv
    linarith
  -- (1 - β) v_{i'} ≤ (1 - β) m_{i'} v_{i'}
  have k2 : (1 - β) * I.val i' j ≤ (1 - β) * (m i' * I.val i' j) := by
    have := mul_le_mul_of_nonneg_left hmi' hnn
    linarith
  linarith
