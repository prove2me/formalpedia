-- Prove2me | solution 1 for RecoveryStorage3SUM.QR.t1a_fit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:02:45.379869+00:00
-- url     : https://prove2.me/submissions/133744cf-2f35-4666-a7d5-21ddd2a7259d

import Mathlib
import Definitions.hex_99.hex_d0.Def_RecoveryStorage3SUM_QT
import Theorems.hex_0a.hex_1d.Thm_RecoveryStorage3SUM_FN_fn_param_bounds

set_option autoImplicit false

namespace RS3_QT_fit

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FN RS3_RR
  RecoveryStorage3SUM.QR

lemma storedList_len (N T D : ℕ) (f dr : ℕ → ℕ) :
    (storedList N T D f dr).length = if rainbowRegime (params N T D f) then
      6 + (params N T D f).ell * ((params N T D f).t * 2) +
        (params N T D f).ell * ((params N T D f).m * 2)
      else 6 + N := by
  unfold storedList
  by_cases h : rainbowRegime (params N T D f)
  · simp only [h, if_true]
    simp [List.length_flatMap, tablePairs, List.length_mergeSort]
    ring
  · simp only [h, if_false]
    simp; ring

lemma pow_big (y : ℕ) (hy : 30 ≤ y) : 400 * y ^ 2 < 2 ^ y := by
  induction y, hy using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ 2 k]; nlinarith

lemma arith (P m t ell l N D X : ℕ) (hm : 1 ≤ m) (ht : 1 ≤ t) (hmt : m * t ≤ P)
    (hP : P ≤ 2 * N) (hl : l = D * X) (hD : 1 ≤ D) (hX : 1 ≤ X)
    (hell : ell * (m * t) ≤ 8 * P * l + m * t - 1) :
    6 + ell * (t * 2) + ell * (m * 2) ≤ 78 * D * X * (N + 2) := by
  have h1 : t * 2 + m * 2 ≤ 4 * (m * t) := by nlinarith
  have h2 : ell * (t * 2) + ell * (m * 2) ≤ 4 * (ell * (m * t)) := by
    rw [← mul_add]; nlinarith
  generalize hE : ell * (m * t) = E at hell h2
  generalize hM : m * t = M at hell hmt h1
  have h3 : E ≤ 8 * P * l + P := by omega
  subst hl
  generalize hY : D * X = Y at h3
  have hY1 : 1 ≤ Y := by rw [← hY]; nlinarith
  have h4 : 78 * D * X * (N + 2) = 78 * Y * (N + 2) := by rw [← hY]; ring
  rw [h4]
  have h5 : 8 * P * Y ≤ 16 * N * Y := by nlinarith
  nlinarith

lemma len_le (N T D : ℕ) (f dr : ℕ → ℕ) (hD : 1 ≤ D) (hN : 1 ≤ N) (hT : 1 ≤ T) (hTN : T ≤ N)
    (hf : IsSelfMap N f) :
    (storedList N T D f dr).length ≤ 78 * D * (Nat.log 2 (N + 2) + 1) * (N + 2) := by
  obtain ⟨K, -, hK⟩ := fn_param_bounds D hD
  have h := hK N T f hN hT hTN hf
  simp only at h
  obtain ⟨-, hP2, -, -, -, hr, -⟩ := h
  rw [storedList_len]
  split_ifs with hreg
  · obtain ⟨hm, ht, -, hmt, -⟩ := hr hreg
    have hell : (params N T D f).ell * ((params N T D f).m * (params N T D f).t) ≤
        8 * (params N T D f).P * (params N T D f).l +
          (params N T D f).m * (params N T D f).t - 1 := Nat.div_mul_le_self _ _
    exact arith _ _ _ _ _ N D _ hm ht hmt hP2 rfl hD (by omega) hell
  · have hY : 1 ≤ D * (Nat.log 2 (N + 2) + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have : 78 * D * (Nat.log 2 (N + 2) + 1) * (N + 2) = 78 * (D * (Nat.log 2 (N + 2) + 1)) * (N + 2) := by ring
    rw [this]
    nlinarith

end RS3_QT_fit

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FN RS3_RR
  RecoveryStorage3SUM.QR in
theorem solution (S : QSt) (hS : S.OK) (N T : ℕ) (f dr : ℕ → ℕ) (hN : 1 ≤ N) (hT : 1 ≤ T)
    (hTN : T ≤ N) (hf : IsSelfMap N f) :
    (storedList N T S.cfg.D f dr).length * wordWidth S.G.bQ N < 2 ^ wordWidth S.G.bQ N := by
  obtain ⟨-, -, hD, -, hfit, -⟩ := hS
  have hlen := RS3_QT_fit.len_le N T S.cfg.D f dr hD hN hT hTN hf
  unfold bFit at hfit
  unfold wordWidth
  generalize S.cfg.D = D at hlen hfit hD
  generalize S.G.bQ = B at hfit
  have hNX : N + 2 < 2 ^ (Nat.log 2 (N + 2) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  generalize Nat.log 2 (N + 2) + 1 = X at hlen hNX
  have hX : 1 ≤ X := by
    rcases Nat.eq_zero_or_pos X with h | h
    · subst h; simp at hNX
    · exact h
  obtain ⟨c, rfl⟩ : ∃ c, B = c + 1 := ⟨B - 1, by omega⟩
  have hc : 319 ≤ c := by omega
  have hy : 30 ≤ c * X := by nlinarith
  have hQ : 78 * D * X * (c + 1) * X ≤ 2 ^ (c * X) := by
    have h1 := RS3_QT_fit.pow_big (c * X) hy
    have hDc : D ≤ 2 * c := by omega
    have h2 : 78 * D * X * (c + 1) * X ≤ 78 * (2 * c) * X * (2 * c) * X := by
      gcongr; omega
    nlinarith
  calc (List.length (storedList N T D f dr)) * ((c + 1) * X)
      ≤ 78 * D * X * (N + 2) * ((c + 1) * X) := Nat.mul_le_mul_right _ hlen
    _ = (N + 2) * (78 * D * X * (c + 1) * X) := by ring
    _ ≤ (N + 2) * 2 ^ (c * X) := Nat.mul_le_mul_left _ hQ
    _ < 2 ^ X * 2 ^ (c * X) := Nat.mul_lt_mul_of_pos_right hNX (by positivity)
    _ = 2 ^ ((c + 1) * X) := by rw [← pow_add]; congr 1; ring
