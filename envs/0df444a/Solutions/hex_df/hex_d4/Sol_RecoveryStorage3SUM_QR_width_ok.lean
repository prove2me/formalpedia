-- Prove2me | solution 1 for RecoveryStorage3SUM.QR.width_ok
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:26:14.941722+00:00
-- url     : https://prove2.me/submissions/48aca9d4-1cb9-45e5-a445-0a6849c64c61

import Mathlib
import Definitions.hex_97.hex_e5.Def_RecoveryStorage3SUM_QR2

set_option autoImplicit false

namespace RS3_QR4W

lemma nat_part (b cJ lq q n m m' : ℕ) (hb : 16 * (cJ + lq + 8) ≤ b) (hlq : q + 1 < 2 ^ (lq + 1))
    (hn : n + 2 < 2 ^ m) (hm : 1 ≤ m) (hcs : m' ≤ q * n) :
    2 ≤ b * m ∧ cJ * m < 2 ^ (b * m - 1) ∧ m' < 2 ^ (b * m - 1) := by
  have hbm : b ≤ b * m := Nat.le_mul_of_pos_right b hm
  have h1 : 16 * (cJ + lq + 8) * m ≤ b * m := Nat.mul_le_mul_right m hb
  refine ⟨by omega, ?_, ?_⟩
  · have hk : cJ * m ≤ b * m - 1 := by
      have : (cJ + 1) * m ≤ 16 * (cJ + lq + 8) * m := Nat.mul_le_mul_right m (by omega)
      have : (cJ + 1) * m = cJ * m + m := by ring
      generalize b * m = B at *
      generalize 16 * (cJ + lq + 8) * m = B' at *
      omega
    exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) hk)
  · have hk : lq + 1 + m ≤ b * m - 1 := by
      have : (lq + 8) * m ≤ 16 * (cJ + lq + 8) * m := Nat.mul_le_mul_right m (by omega)
      have : lq + 8 ≤ (lq + 8) * m := Nat.le_mul_of_pos_right _ hm
      have : 8 * m ≤ (lq + 8) * m := Nat.mul_le_mul_right m (by omega)
      have : 8 * m = m + 7 * m := by ring
      generalize b * m = B at *
      generalize 16 * (cJ + lq + 8) * m = B' at *
      generalize (lq + 8) * m = B'' at *
      omega
    have h2 : q * n < 2 ^ (lq + 1) * 2 ^ m := by
      calc q * n ≤ (q + 1) * (n + 2) := Nat.mul_le_mul (by omega) (by omega)
        _ < 2 ^ (lq + 1) * 2 ^ m := Nat.mul_lt_mul'' hlq hn
    rw [← pow_add] at h2
    exact lt_of_le_of_lt hcs (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) hk))

end RS3_QR4W

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.QR

theorem solution (S : QSt) (hS : S.OK) : ∀ X : QCtx, X.S = S →
    2 ≤ X.w ∧ (X.JJ : ℤ) < 2 ^ (X.w - 1) ∧ (X.cs.length : ℤ) < 2 ^ (X.w - 1) := by
  intro X hX
  obtain ⟨-, -, -, -, -, -, -, -, hb⟩ := hS
  have hb' : 16 * (X.cfg.cJ + Nat.log 2 (X.S.q + 1) + 8) ≤ X.b := by
    have e1 : X.b = S.b := by simp only [QCtx.b, hX]
    have e2 : X.cfg = S.cfg := by simp only [QCtx.cfg, hX]
    rw [e1, e2, hX]; unfold b0 at hb; omega
  have hlq : X.S.q + 1 < 2 ^ (Nat.log 2 (X.S.q + 1) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hn : X.n + 2 < 2 ^ (Nat.log 2 (X.n + 2) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hcs : X.cs.length ≤ X.S.q * X.n := X.hq.cs_length
  have h := RS3_QR4W.nat_part X.b X.cfg.cJ _ _ _ _ _ hb' hlq hn (by omega) hcs
  have hJ : X.JJ = X.cfg.cJ * (Nat.log 2 (X.n + 2) + 1) := by
    simp only [QCtx.JJ, RecoveryStorage3SUM.Variant.Cfg.J, RecoveryStorage3SUM.Variant.lg,
      X.hleg.as_length]
  have hw : X.w = X.b * (Nat.log 2 (X.n + 2) + 1) := rfl
  rw [hJ, hw]
  refine ⟨h.1, ?_, ?_⟩
  · exact_mod_cast h.2.1
  · exact_mod_cast h.2.2
