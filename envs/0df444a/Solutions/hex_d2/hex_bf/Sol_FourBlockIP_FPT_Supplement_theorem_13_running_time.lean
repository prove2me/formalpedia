-- Prove2me | solution 1 for FourBlockIP.FPT.Supplement.theorem_13_running_time
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:57:00.551154+00:00
-- url     : https://prove2.me/submissions/45967b0c-b682-4c91-8137-475e1c4cbcad

import Mathlib
import Definitions.hex_a7.hex_67.Def_FourBlockIP_FPT_Framework
import Definitions.hex_a4.hex_0c.Def_FourBlockIP_FPT_Supplement_FairMatchingIP

namespace FourBlockIP.FPT.Supplement.T13TAux

open FourBlockIP.FPT FourBlockIP.FPT.Supplement

theorem log_mul_le (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Nat.log 2 (a * b) ≤ Nat.log 2 a + Nat.log 2 b + 1 := by
  apply Nat.le_of_lt_succ
  apply Nat.log_lt_of_lt_pow (by positivity)
  calc a * b < 2 ^ (Nat.log 2 a).succ * 2 ^ (Nat.log 2 b).succ :=
        Nat.mul_lt_mul'' (Nat.lt_pow_succ_log_self (by norm_num) a)
          (Nat.lt_pow_succ_log_self (by norm_num) b)
    _ = 2 ^ (Nat.log 2 a + Nat.log 2 b + 1).succ := by
        rw [← pow_add]; congr 1; omega

theorem log_le_self' (a : ℕ) : Nat.log 2 a ≤ a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · exact (Nat.log_lt_of_lt_pow ha.ne' (Nat.lt_two_pow_self)).le

theorem one_le_log2 (x : ℕ) : 1 ≤ Nat.log 2 (x + 2) := Nat.log_pos (by norm_num) (by omega)

theorem le_two_pow (x : ℕ) : x ≤ 2 ^ x := (Nat.lt_two_pow_self).le

theorem logM (nC : ℕ) : Nat.log 2 (max nC 1 + 2) ≤ Nat.log 2 (nC + 2) := by
  rcases nC with _ | n
  · have h1 : Nat.log 2 3 ≤ 1 :=
      Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by norm_num) (by norm_num))
    have h2 := one_le_log2 0
    simpa using h1.trans h2
  · have : max (n + 1) 1 = n + 1 := by omega
    rw [this]

theorem logN (T M L1 : ℕ) (hT : 1 ≤ T) (hM : 1 ≤ M) (hL : Nat.log 2 (M + 2) ≤ L1)
    (hL1 : 1 ≤ L1) : Nat.log 2 (T * M + 2) ≤ (Nat.log 2 (T + 2) + 2) * L1 := by
  have h1 : Nat.log 2 (T * M + 2) ≤ Nat.log 2 ((T + 2) * (M + 2)) :=
    Nat.log_mono_right (by nlinarith)
  have h2 := log_mul_le (T + 2) (M + 2) (by omega) (by omega)
  nlinarith

theorem two_k (k : ℕ) : max k 1 + k ≤ 2 ^ k := by
  rcases k with _ | k
  · simp
  · have : k < 2 ^ k := Nat.lt_two_pow_self
    rw [pow_succ]; omega

/-- the `k`-dependent factor -/
theorem factor_le (c k t : ℕ) (ht : t ≤ 2 * 4 ^ k) :
    2 ^ ((c * (max k 1 + (2 ^ k + k)) * max 1 1) ^ (max k 1 * (max k 1 + (2 ^ k + k))) *
        max (k + k) 1 + c * (max (k + k) 1) ^ 2 * Nat.log 2 (max (k + k) 1 + 2)) *
      c * max t 1 * (Nat.log 2 (max t 1 + 2) + 2) ^ c ≤
      2 ^ (2 ^ (2 ^ ((3 * c + 5) * (k + 1)))) := by
  have hk : k < 2 ^ k := Nat.lt_two_pow_self
  have h2k := two_k k
  set X := 2 ^ (k + 1) with hXdef
  have hX : X = 2 * 2 ^ k := by rw [hXdef, pow_succ]; ring
  have hrs : max k 1 + (2 ^ k + k) ≤ X := by omega
  have hrr : max k 1 ≤ X := by omega
  have hpp : max (k + k) 1 ≤ X := by omega
  have hX2 : 2 ≤ X := by have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
  set Z := c + X with hZdef
  have hZ2 : 2 ≤ Z := by omega
  have hcZ : c ≤ Z := by omega
  have hXZ : X ≤ Z := by omega
  have hZpow : Z ≤ 2 ^ Z := le_two_pow Z
  have hZc : Z ≤ 2 ^ (c + (k + 1)) := by
    have hc : c + 1 ≤ 2 ^ c := Nat.lt_two_pow_self
    rw [pow_add]
    show c + X ≤ 2 ^ c * X
    nlinarith
  have h4 : 4 ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  have hT : max t 1 ≤ Z * Z := by
    have : 2 * 4 ^ k ≤ X * X := by rw [hX, h4]; nlinarith
    have : X * X ≤ Z * Z := Nat.mul_le_mul hXZ hXZ
    have : 1 ≤ X * X := by nlinarith
    omega
  set T := max t 1 with hTdef
  have hT1 : 1 ≤ T := le_max_right _ _
  clear_value T
  -- exponent E
  set E := (c * (max k 1 + (2 ^ k + k)) * max 1 1) ^ (max k 1 * (max k 1 + (2 ^ k + k))) *
        max (k + k) 1 + c * (max (k + k) 1) ^ 2 * Nat.log 2 (max (k + k) 1 + 2) with hEdef
  clear_value Z X
  have hZZ : Z * Z ≤ 2 ^ (2 * Z) := by
    rw [two_mul, pow_add]; exact Nat.mul_le_mul hZpow hZpow
  have hbase : c * (max k 1 + (2 ^ k + k)) * max 1 1 ≤ Z * Z := by
    simp only [max_self, mul_one]; exact Nat.mul_le_mul hcZ (hrs.trans hXZ)
  have hexp : max k 1 * (max k 1 + (2 ^ k + k)) ≤ Z * Z :=
    Nat.mul_le_mul (hrr.trans hXZ) (hrs.trans hXZ)
  have hpow1 : (c * (max k 1 + (2 ^ k + k)) * max 1 1) ^ (max k 1 * (max k 1 + (2 ^ k + k)))
      ≤ 2 ^ (2 * Z * (Z * Z)) := by
    calc _ ≤ (Z * Z) ^ (max k 1 * (max k 1 + (2 ^ k + k))) := Nat.pow_le_pow_left hbase _
      _ ≤ (Z * Z) ^ (Z * Z) := Nat.pow_le_pow_right (by nlinarith) hexp
      _ ≤ (2 ^ (2 * Z)) ^ (Z * Z) := Nat.pow_le_pow_left hZZ _
      _ = 2 ^ (2 * Z * (Z * Z)) := by rw [← pow_mul]
  have hE1 : (c * (max k 1 + (2 ^ k + k)) * max 1 1) ^ (max k 1 * (max k 1 + (2 ^ k + k))) *
        max (k + k) 1 ≤ 2 ^ (2 * Z * (Z * Z)) * 2 ^ Z :=
    Nat.mul_le_mul hpow1 ((hpp.trans hXZ).trans hZpow)
  have hlogpp : Nat.log 2 (max (k + k) 1 + 2) ≤ Z + 2 :=
    (log_le_self' _).trans (by omega)
  have hE2 : c * (max (k + k) 1) ^ 2 * Nat.log 2 (max (k + k) 1 + 2) ≤ Z * (Z * Z) * (Z + 2) := by
    have : (max (k + k) 1) ^ 2 ≤ Z * Z := by
      rw [sq]; exact Nat.mul_le_mul (hpp.trans hXZ) (hpp.trans hXZ)
    exact Nat.mul_le_mul (Nat.mul_le_mul hcZ this) hlogpp
  -- the rest
  have hLT : Nat.log 2 (T + 2) + 2 ≤ 2 ^ (2 * Z + 2) := by
    have h1 : Nat.log 2 (T + 2) ≤ T + 2 := log_le_self' _
    have h2 : 2 ^ (2 * Z + 2) = 4 * 2 ^ (2 * Z) := by rw [pow_add]; ring
    rw [h2]; nlinarith
  have hLTc : (Nat.log 2 (T + 2) + 2) ^ c ≤ 2 ^ ((2 * Z + 2) * Z) := by
    calc _ ≤ (2 ^ (2 * Z + 2)) ^ c := Nat.pow_le_pow_left hLT _
      _ ≤ (2 ^ (2 * Z + 2)) ^ Z := Nat.pow_le_pow_right (Nat.one_le_two_pow) hcZ
      _ = _ := by rw [← pow_mul]
  have hrest : c * T * (Nat.log 2 (T + 2) + 2) ^ c ≤ 2 ^ (Z + 2 * Z + (2 * Z + 2) * Z) := by
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (hcZ.trans hZpow) (hT.trans hZZ)) hLTc
  -- polynomial part
  have hpoly : Z * (Z * Z) * (Z + 2) + (Z + 2 * Z + (2 * Z + 2) * Z) ≤ (Z + 2) ^ 4 := by
    have e1 : (Z + 2) ^ 4 = Z * (Z * Z) * (Z + 2) + 6 * (Z * (Z * Z)) + 24 * (Z * Z) + 32 * Z + 16 := by
      ring
    have e2 : (2 * Z + 2) * Z = 2 * (Z * Z) + 2 * Z := by ring
    rw [e1, e2]; omega
  have hlin4 : (Z + 2) * 4 ≤ 2 * Z * (Z * Z) + Z := by
    have h1 : 2 * Z ≤ Z * Z := Nat.mul_le_mul_right Z hZ2
    have h2 : 2 * Z * 4 ≤ 2 * Z * (Z * Z) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hZ2 hZ2)
    omega
  have hpoly2 : (Z + 2) ^ 4 ≤ 2 ^ (2 * Z * (Z * Z) + Z) := by
    calc (Z + 2) ^ 4 ≤ (2 ^ (Z + 2)) ^ 4 := Nat.pow_le_pow_left (le_two_pow _) _
      _ = 2 ^ ((Z + 2) * 4) := by rw [← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hlin4
  have hsum : E + (Z + 2 * Z + (2 * Z + 2) * Z) ≤ 2 ^ (2 * Z * (Z * Z) + Z + 1) := by
    have : 2 ^ (2 * Z * (Z * Z) + Z + 1) = 2 ^ (2 * Z * (Z * Z)) * 2 ^ Z * 2 := by
      rw [pow_succ, pow_add]
    rw [this, hEdef]
    have := pow_add 2 (2 * Z * (Z * Z)) Z
    omega
  have hZ3 : Z * (Z * Z) ≤ 2 ^ (3 * (c + (k + 1))) := by
    have : 2 ^ (3 * (c + (k + 1))) = 2 ^ (c + (k + 1)) * (2 ^ (c + (k + 1)) * 2 ^ (c + (k + 1))) := by
      rw [← pow_add, ← pow_add]; ring_nf
    rw [this]; exact Nat.mul_le_mul hZc (Nat.mul_le_mul hZc hZc)
  have hlin : 2 * Z * (Z * Z) + Z + 1 ≤ 2 ^ ((3 * c + 5) * (k + 1)) := by
    have h1 : 2 * Z * (Z * Z) + Z + 1 ≤ 4 * (Z * (Z * Z)) := by
      have e : 2 * Z * (Z * Z) = 2 * (Z * (Z * Z)) := by ring
      have h0 : Z * 1 ≤ Z * (Z * Z) := Nat.mul_le_mul_left _ (show 1 ≤ Z * Z from le_trans (by norm_num) (Nat.mul_le_mul hZ2 hZ2))
      omega
    have h2 : 4 * 2 ^ (3 * (c + (k + 1))) = 2 ^ (3 * (c + (k + 1)) + 2) := by
      rw [pow_add]; ring
    have h3 : 2 ^ (3 * (c + (k + 1)) + 2) ≤ 2 ^ ((3 * c + 5) * (k + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (by
        have e : (3 * c + 5) * (k + 1) = 3 * c * k + 3 * c + 5 * k + 5 := by ring
        rw [e]; omega)
    omega
  calc 2 ^ E * c * T * (Nat.log 2 (T + 2) + 2) ^ c
      = 2 ^ E * (c * T * (Nat.log 2 (T + 2) + 2) ^ c) := by ring
    _ ≤ 2 ^ E * 2 ^ (Z + 2 * Z + (2 * Z + 2) * Z) := Nat.mul_le_mul_left _ hrest
    _ = 2 ^ (E + (Z + 2 * Z + (2 * Z + 2) * Z)) := (pow_add 2 E _).symm
    _ ≤ 2 ^ (2 ^ (2 * Z * (Z * Z) + Z + 1)) := Nat.pow_le_pow_right (by norm_num) hsum
    _ ≤ 2 ^ (2 ^ (2 ^ ((3 * c + 5) * (k + 1)))) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hlin)

theorem bound_general (c k nC nU t D : ℕ) (ht : t ≤ 2 * 4 ^ k) (hD : D ≤ nU) :
    2 ^ ((c * (max k 1 + (2 ^ k + k)) * max 1 1) ^ (max k 1 * (max k 1 + (2 ^ k + k))) *
        max (k + k) 1 + c * (max (k + k) 1) ^ 2 * Nat.log 2 (max (k + k) 1 + 2)) *
      c * (max t 1 * max nC 1) * (Nat.log 2 (max t 1 * max nC 1 + 2)) ^ c *
      (Nat.log 2 (D + 2)) ^ c ≤
      2 ^ (2 ^ (2 ^ ((3 * c + 5) * (k + 1)))) * max nC 1 *
        (Nat.log 2 (nC + 2)) ^ c * (Nat.log 2 (nU + 2)) ^ c := by
  have hF := factor_le c k t ht
  set F := 2 ^ ((c * (max k 1 + (2 ^ k + k)) * max 1 1) ^ (max k 1 * (max k 1 + (2 ^ k + k))) *
        max (k + k) 1 + c * (max (k + k) 1) ^ 2 * Nat.log 2 (max (k + k) 1 + 2)) with hFdef
  set T := max t 1
  set M := max nC 1
  have hlogD : (Nat.log 2 (D + 2)) ^ c ≤ (Nat.log 2 (nU + 2)) ^ c :=
    Nat.pow_le_pow_left (Nat.log_mono_right (by omega)) _
  have hlogN : (Nat.log 2 (T * M + 2)) ^ c ≤ (Nat.log 2 (T + 2) + 2) ^ c * (Nat.log 2 (nC + 2)) ^ c := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (logN T M _ (le_max_right _ _) (le_max_right _ _) (logM nC)
      (one_le_log2 _)) _
  calc F * c * (T * M) * (Nat.log 2 (T * M + 2)) ^ c * (Nat.log 2 (D + 2)) ^ c
      ≤ F * c * (T * M) * ((Nat.log 2 (T + 2) + 2) ^ c * (Nat.log 2 (nC + 2)) ^ c) *
          (Nat.log 2 (nU + 2)) ^ c :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hlogN) hlogD
    _ = (F * c * T * (Nat.log 2 (T + 2) + 2) ^ c) * M * (Nat.log 2 (nC + 2)) ^ c *
          (Nat.log 2 (nU + 2)) ^ c := by ring
    _ ≤ _ := by gcongr

theorem fmM_le (k : ℕ) : fmM k + k ≤ 2 * 4 ^ k := by
  have h1 : fmM k ≤ 2 ^ k * k := by
    unfold fmM FMPair
    refine (Fintype.card_subtype_le _).trans ?_
    simp [Fintype.card_prod, Fintype.card_finset]
  have hk : k < 2 ^ k := Nat.lt_two_pow_self
  have h4 : 4 ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  have : 2 ^ k * k ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_left _ hk.le
  have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  nlinarith

theorem dom_le (I : FairMatchingInstance) (h1 : 0 ≤ I.qMinus) (h2 : I.qMinus ≤ (I.nU : ℤ))
    (h3 : 0 ≤ I.qPlus) (h4 : I.qPlus ≤ (I.nU : ℤ)) (h5 : I.ell ≤ I.nU) :
    domainLength (fmL I) (fmU I) ≤ I.nU := by
  unfold domainLength
  apply Finset.sup_le
  intro j _
  rcases j with j | ⟨c, j⟩
  · induction j using Fin.addCases with
    | left i => simp [fmL, fmU]
    | right i => simp only [fmL, fmU, Fin.addCases_right]; omega
  · induction j using Fin.addCases with
    | left i =>
      simp only [fmL, fmU, Fin.addCases_left, fmN, sub_zero, Int.natAbs_natCast]
      exact (Finset.card_filter_le _ _).trans (by simp)
    | right i => simp only [fmL, fmU, Fin.addCases_right, sub_zero, Int.natAbs_natCast]; exact h5

end FourBlockIP.FPT.Supplement.T13TAux

open FourBlockIP.FPT FourBlockIP.FPT.Supplement in
theorem solution (c : ℕ) : ∃ a e : ℕ, ∀ I : FairMatchingInstance,
    0 ≤ I.qMinus → I.qMinus ≤ (I.nU : ℤ) → 0 ≤ I.qPlus → I.qPlus ≤ (I.nU : ℤ) → I.ell ≤ I.nU →
    goalBound c (fmInstance I) ≤
      2 ^ (2 ^ (2 ^ (a * (I.k + 1)))) * max I.nC 1 *
        (Nat.log 2 (I.nC + 2)) ^ e * (Nat.log 2 (I.nU + 2)) ^ e := by
  refine ⟨3 * c + 5, c, ?_⟩
  intro I h1 h2 h3 h4 h5
  exact FourBlockIP.FPT.Supplement.T13TAux.bound_general c I.k I.nC I.nU (fmM I.k + I.k)
    (domainLength (fmL I) (fmU I)) (FourBlockIP.FPT.Supplement.T13TAux.fmM_le I.k)
    (FourBlockIP.FPT.Supplement.T13TAux.dom_le I h1 h2 h3 h4 h5)
