-- Prove2me | solution 1 for RecoveryStorage3SUM.QR.t1b
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:00:46.132254+00:00
-- url     : https://prove2.me/submissions/0cb77c00-538b-4321-859e-4f8e48c406fd

import Mathlib
import Definitions.hex_99.hex_d0.Def_RecoveryStorage3SUM_QT

set_option autoImplicit false

namespace RS3_QT_t1b

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param
  RecoveryStorage3SUM.FN RS3_RR RecoveryStorage3SUM.QR
open RecoveryStorage3SUM.Variant (lg iroot rootP)

theorem iroot_pow_le (x v : ℕ) (hv : 0 < v) : iroot x v ^ v ≤ x := by
  unfold iroot
  exact Nat.findGreatest_spec (P := fun r => r ^ v ≤ x) (Nat.zero_le x)
    (by simp [zero_pow hv.ne'])

theorem rootP_le (n u v k : ℕ) (hv : 0 < v) (hu : u ≤ k * v) : rootP n u v ≤ (n + 1) ^ k := by
  have h1 := iroot_pow_le (n ^ u) v hv
  have h2 : n ^ u ≤ ((n + 1) ^ k) ^ v := by
    rw [← pow_mul]
    calc n ^ u ≤ (n + 1) ^ u := Nat.pow_le_pow_left (Nat.le_succ n) u
      _ ≤ (n + 1) ^ (k * v) := Nat.pow_le_pow_right (Nat.succ_pos n) hu
  exact (Nat.pow_le_pow_iff_left hv.ne').mp (h1.trans h2)

theorem len_sub (l l' : List ℤ) (hn : l.Nodup) (hs : ∀ a ∈ l, a ∈ l') : l.length ≤ l'.length := by
  rw [← List.toFinset_card_of_nodup hn]
  exact (Finset.card_le_card (fun a ha => by simp at ha ⊢; exact hs a ha)).trans
    (List.toFinset_card_le l')

theorem w_eq (X : QCtx) : X.w = X.S.b * (Nat.log 2 (X.n + 2) + 1) := rfl

theorem M_bounds (cJ cK q H : ℕ) :
    let M := (cJ + 1) * (cK + 1) * (q + 1) * (H + 1)
    1 ≤ M ∧ cJ ≤ M ∧ cK ≤ M ∧ q ≤ M ∧ H ≤ M ∧ cJ * cK ≤ M ∧ cJ * cK * q ≤ M := by
  intro M
  have key : ∀ x y : ℕ, 1 ≤ y → x ≤ x * y := fun x y hy => Nat.le_mul_of_pos_right x hy
  have m3 : (cJ + 1) * (cK + 1) * (q + 1) ≤ M := key _ _ (by omega)
  have m2 : (cJ + 1) * (cK + 1) ≤ M := le_trans (key _ _ (by omega)) m3
  have m1 : cJ + 1 ≤ M := le_trans (key _ _ (by omega)) m2
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans (by have := Nat.le_mul_of_pos_left (cK + 1) (show 0 < cJ + 1 by omega); omega) m2
  · exact le_trans (by
      have := Nat.le_mul_of_pos_left (q + 1) (show 0 < (cJ + 1) * (cK + 1) by positivity)
      omega) m3
  · have := Nat.le_mul_of_pos_left (H + 1)
      (show 0 < (cJ + 1) * (cK + 1) * (q + 1) by positivity)
    show H ≤ (cJ + 1) * (cK + 1) * (q + 1) * (H + 1); omega
  · exact le_trans (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)) m2
  · exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))
      (Nat.le_succ _)) m3

theorem arithY (A M kp J K L T Rp cs as bs Mx n cJ cK q H : ℕ) (hA1 : 1 ≤ A) (hM1 : 1 ≤ M)
    (hcJ : cJ ≤ M) (hcK : cK ≤ M) (hq : q ≤ M) (hH : H ≤ M) (hcJK : cJ * cK ≤ M)
    (hcJKq : cJ * cK * q ≤ M) (hJ : J ≤ cJ * A) (hK : K ≤ cK * A) (hL : L ≤ 6 * A ^ 3)
    (hT : T ≤ A) (hRp : Rp ≤ A ^ 5) (hcs : cs ≤ q * A) (has : as ≤ A) (hbs : bs ≤ A)
    (hMx : Mx ≤ H * A ^ kp) (hn : n ≤ A) :
    4 + as + bs + cs + (5 + J * (2 + cs * K * L)) * (4 * Mx + 1) + 32 * (J * K * L + cs + J) +
      J + K + L + T + 2 * Rp + n + K * L + 200 ≤ 1024 * (M ^ 2 * A ^ (kp + 6)) := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = M ^ 2 * A ^ (kp + 6) := ⟨_, rfl⟩
  rw [← hY]
  have hAp : ∀ j, j ≤ kp + 6 → A ^ j ≤ A ^ (kp + 6) := fun j hj => Nat.pow_le_pow_right hA1 hj
  have hMM : M ≤ M ^ 2 := by nlinarith
  have hMY : ∀ j, j ≤ kp + 6 → M * A ^ j ≤ Y := by
    intro j hj
    rw [hY]
    exact Nat.mul_le_mul hMM (hAp j hj)
  have hA6 : A ≤ A ^ 6 := by
    calc A = A ^ 1 := (pow_one A).symm
      _ ≤ A ^ 6 := Nat.pow_le_pow_right hA1 (by norm_num)
  have h6 : 1 ≤ A ^ 6 := Nat.one_le_pow _ _ hA1
  have hMA6 : 1 ≤ M * A ^ 6 := Nat.mul_le_mul hM1 h6
  have hub : 5 + J * (2 + cs * K * L) ≤ 13 * (M * A ^ 6) := by
    have e1 : J * (2 + cs * K * L) ≤ (cJ * A) * (2 + (q * A) * (cK * A) * (6 * A ^ 3)) := by
      gcongr
    have e2 : (cJ * A) * (2 + (q * A) * (cK * A) * (6 * A ^ 3)) =
        2 * (cJ * A) + 6 * ((cJ * cK * q) * A ^ 6) := by ring
    have e3 : cJ * A ≤ M * A ^ 6 := Nat.mul_le_mul hcJ hA6
    have e4 : (cJ * cK * q) * A ^ 6 ≤ M * A ^ 6 := Nat.mul_le_mul_right _ hcJKq
    omega
  have hkp1 : 1 ≤ M * A ^ kp := Nat.mul_le_mul hM1 (Nat.one_le_pow _ _ hA1)
  have hmx : 4 * Mx + 1 ≤ 5 * (M * A ^ kp) := by
    have := Nat.mul_le_mul_right (A ^ kp) hH
    omega
  have hP1 : (5 + J * (2 + cs * K * L)) * (4 * Mx + 1) ≤ 65 * Y := by
    calc (5 + J * (2 + cs * K * L)) * (4 * Mx + 1) ≤ (13 * (M * A ^ 6)) * (5 * (M * A ^ kp)) :=
          Nat.mul_le_mul hub hmx
      _ = 65 * Y := by rw [hY]; ring
  have hJKL : J * K * L ≤ 6 * Y := by
    calc J * K * L ≤ (cJ * A) * (cK * A) * (6 * A ^ 3) := by gcongr
      _ = 6 * ((cJ * cK) * A ^ 5) := by ring
      _ ≤ 6 * (M * A ^ 5) := by gcongr
      _ ≤ 6 * Y := by gcongr; exact hMY 5 (by omega)
  have hKL : K * L ≤ 6 * Y := by
    calc K * L ≤ (cK * A) * (6 * A ^ 3) := by gcongr
      _ = 6 * (cK * A ^ 4) := by ring
      _ ≤ 6 * (M * A ^ 4) := by gcongr
      _ ≤ 6 * Y := by gcongr; exact hMY 4 (by omega)
  have hY1 : ∀ x, x ≤ M → x * A ≤ Y := fun x hx => by
    calc x * A ≤ M * A ^ 1 := by rw [pow_one]; gcongr
      _ ≤ Y := hMY 1 (by omega)
  have hA' : A ≤ Y := by have := hY1 1 hM1; omega
  have hcsY : cs ≤ Y := hcs.trans (hY1 q hq)
  have hJY : J ≤ Y := hJ.trans (hY1 cJ hcJ)
  have hKY : K ≤ Y := hK.trans (hY1 cK hcK)
  have hLY : L ≤ 6 * Y := hL.trans (by
    gcongr
    calc A ^ 3 ≤ M * A ^ 3 := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ Y := hMY 3 (by omega))
  have hRpY : Rp ≤ Y := hRp.trans (by
    calc A ^ 5 ≤ M * A ^ 5 := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ Y := hMY 5 (by omega))
  have hY0 : 1 ≤ Y := le_trans hA1 hA'
  omega

theorem exp_bound (b l kp bQ bF lH lq cJ cK : ℕ) (hl : 1 ≤ l)
    (hb : 16 * (bQ + bF + kp + lH + lq + cJ + cK + 8) ≤ b) :
    10 + 2 * (cJ + cK + (lq + 1) + (lH + 1)) + l * (kp + 6) + 4 ≤ b * l ∧ 16 ≤ b * l := by
  set β := bQ + bF + kp + lH + lq + cJ + cK + 8
  have h1 : kp + 6 ≤ β := by omega
  have h2 : 14 + 2 * (cJ + cK + (lq + 1) + (lH + 1)) ≤ 15 * β := by omega
  have h3 : 16 * β * l ≤ b * l := Nat.mul_le_mul_right _ hb
  have h4 : l * (kp + 6) ≤ β * l := by rw [mul_comm]; exact Nat.mul_le_mul_right _ h1
  have h5 : 15 * β ≤ 15 * β * l := Nat.le_mul_of_pos_right _ hl
  refine ⟨by nlinarith, by nlinarith⟩

theorem poly_bound (X : QCtx) (hS : X.S.OK) :
    4 + X.as'.length + X.bs'.length + X.cs.length + X.ub * (4 * X.Mx + 1) +
      32 * (X.JJ * X.KK * X.LL + X.cs.length + X.JJ) + X.JJ + X.KK + X.LL + X.TT + 2 * X.Rp +
      X.n + X.KK * X.LL + 200 < 2 ^ (X.w - 3) ∧ 16 ≤ X.w := by
  obtain ⟨hc0, hac0, -, -, -, -, -, -, hb⟩ := hS
  have hc : 0 < X.cfg.c := hc0
  have hac : 2 * X.cfg.a ≤ X.cfg.c := hac0
  have hn : X.as.length = X.n := X.hleg.as_length
  set l := Nat.log 2 (X.n + 2) + 1 with hl
  obtain ⟨A, hA⟩ : ∃ A, A = 2 ^ l := ⟨_, rfl⟩
  have hnA : X.n + 2 ≤ A := hA ▸ (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have hlA : l ≤ A := hA ▸ (Nat.lt_two_pow_self).le
  have hl1 : 1 ≤ l := by omega
  have hA1 : 1 ≤ A := by omega
  have hlg : lg X.as.length = l := by rw [hn]; rfl
  have hJ : X.JJ ≤ X.cfg.cJ * A := by
    show X.cfg.cJ * lg X.as.length ≤ _; rw [hlg]; exact Nat.mul_le_mul_left _ hlA
  have hK : X.KK ≤ X.cfg.cK * A := by
    show X.cfg.cK * lg X.as.length ≤ _; rw [hlg]; exact Nat.mul_le_mul_left _ hlA
  have hr1 : ∀ u v, 0 < v → u ≤ v → max 1 (rootP X.as.length u v) ≤ A := by
    intro u v hv huv
    have := rootP_le X.as.length u v 1 hv (by omega)
    have h' : (X.as.length + 1) ^ 1 ≤ A := by rw [pow_one, hn]; omega
    omega
  have hL : X.LL ≤ 6 * A ^ 3 := by
    show 6 * (max 1 (rootP X.as.length (X.cfg.c - 2 * X.cfg.a) (2 * X.cfg.c)) *
      lg X.as.length ^ 2) ≤ _
    rw [hlg]
    have h1 := hr1 (X.cfg.c - 2 * X.cfg.a) (2 * X.cfg.c) (by omega) (by omega)
    have h2 : l ^ 2 ≤ A ^ 2 := Nat.pow_le_pow_left hlA 2
    calc 6 * (max 1 (rootP X.as.length (X.cfg.c - 2 * X.cfg.a) (2 * X.cfg.c)) * l ^ 2)
        ≤ 6 * (A * A ^ 2) := by gcongr
      _ = 6 * A ^ 3 := by ring
  have hT : X.TT ≤ A := hr1 (2 * X.cfg.a) X.cfg.c hc hac
  have hRp : X.Rp ≤ A ^ 5 := by
    show rootP X.as.length (3 * X.cfg.c + 2 * X.cfg.a) (2 * X.cfg.c) * lg X.as.length ^ 3 ≤ _
    rw [hlg]
    have h1 := rootP_le X.as.length (3 * X.cfg.c + 2 * X.cfg.a) (2 * X.cfg.c) 2 (by omega)
      (by omega)
    have h1' : (X.as.length + 1) ^ 2 ≤ A ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : l ^ 3 ≤ A ^ 3 := Nat.pow_le_pow_left hlA 3
    calc rootP X.as.length (3 * X.cfg.c + 2 * X.cfg.a) (2 * X.cfg.c) * l ^ 3
        ≤ A ^ 2 * A ^ 3 := Nat.mul_le_mul (h1.trans h1') h2
      _ = A ^ 5 := by ring
  have hcs : X.cs.length ≤ X.S.q * A :=
    X.hq.cs_length.trans (Nat.mul_le_mul_left _ (by omega))
  have has : X.as'.length ≤ A := by
    have := len_sub X.as' X.as X.hq.as'_nodup X.hq.as'_subset; omega
  have hbs : X.bs'.length ≤ A := by
    have := len_sub X.bs' X.bs X.hq.bs'_nodup X.hq.bs'_subset
    have := X.hleg.bs_length; omega
  have hMx : X.Mx ≤ X.S.H * A ^ X.S.kp := by
    show X.S.H * (X.n + 2) ^ X.S.kp ≤ _
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnA _)
  obtain ⟨hM1, hcJ, hcK, hq, hH, hcJK, hcJKq⟩ := M_bounds X.cfg.cJ X.cfg.cK X.S.q X.S.H
  have hsum := arithY A _ X.S.kp X.JJ X.KK X.LL X.TT X.Rp X.cs.length X.as'.length
    X.bs'.length X.Mx X.n X.cfg.cJ X.cfg.cK X.S.q X.S.H hA1 hM1 hcJ hcK hq hH hcJK hcJKq hJ hK hL
    hT hRp hcs has hbs hMx (by omega)
  have hub : X.ub = 5 + X.JJ * (2 + X.cs.length * X.KK * X.LL) := rfl
  rw [← hub] at hsum
  set lq := Nat.log 2 (X.S.q + 1)
  set lH := Nat.log 2 X.S.H
  have hMp : (X.cfg.cJ + 1) * (X.cfg.cK + 1) * (X.S.q + 1) * (X.S.H + 1) ≤
      2 ^ (X.cfg.cJ + X.cfg.cK + (lq + 1) + (lH + 1)) := by
    rw [pow_add, pow_add, pow_add]
    have e1 : X.cfg.cJ + 1 ≤ 2 ^ X.cfg.cJ := Nat.lt_two_pow_self
    have e2 : X.cfg.cK + 1 ≤ 2 ^ X.cfg.cK := Nat.lt_two_pow_self
    have e3 : X.S.q + 1 ≤ 2 ^ (lq + 1) := (Nat.lt_pow_succ_log_self (by norm_num) _).le
    have e4 : X.S.H + 1 ≤ 2 ^ (lH + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    gcongr
  set γ := X.cfg.cJ + X.cfg.cK + (lq + 1) + (lH + 1)
  have hYp : 1024 * (((X.cfg.cJ + 1) * (X.cfg.cK + 1) * (X.S.q + 1) * (X.S.H + 1)) ^ 2 *
      A ^ (X.S.kp + 6)) ≤ 2 ^ (10 + 2 * γ + l * (X.S.kp + 6)) := by
    have : ((X.cfg.cJ + 1) * (X.cfg.cK + 1) * (X.S.q + 1) * (X.S.H + 1)) ^ 2 ≤ (2 ^ γ) ^ 2 :=
      Nat.pow_le_pow_left hMp 2
    have e1 : A ^ (X.S.kp + 6) = 2 ^ (l * (X.S.kp + 6)) := by rw [hA, ← pow_mul]
    have e2 : (2 ^ γ) ^ 2 = 2 ^ (2 * γ) := by rw [← pow_mul, mul_comm]
    calc 1024 * (((X.cfg.cJ + 1) * (X.cfg.cK + 1) * (X.S.q + 1) * (X.S.H + 1)) ^ 2 *
          A ^ (X.S.kp + 6)) ≤ 1024 * ((2 ^ γ) ^ 2 * A ^ (X.S.kp + 6)) := by gcongr
      _ = 2 ^ 10 * 2 ^ (2 * γ) * 2 ^ (l * (X.S.kp + 6)) := by rw [e1, e2]; ring
      _ = 2 ^ (10 + 2 * γ + l * (X.S.kp + 6)) := by rw [← pow_add, ← pow_add]
  obtain ⟨hexp, hw16⟩ := exp_bound X.S.b l X.S.kp X.S.G.bQ X.S.G.bF lH lq X.cfg.cJ X.cfg.cK hl1 hb
  have hw : X.w = X.S.b * l := rfl
  refine ⟨lt_of_le_of_lt (hsum.trans hYp) ?_, by rw [hw]; exact hw16⟩
  exact Nat.pow_lt_pow_right (by norm_num) (by rw [hw]; omega)

theorem W_bound (X : QCtx) (hw : 4 ≤ X.w) : X.W < 2 ^ (X.w - 2) := by
  have h1 : X.W * X.w < 2 ^ X.w := by
    have := X.hsto.1
    have h2 := (X.mP 0).isLt
    unfold QCtx.W QCtx.ws; rw [← this]; exact h2
  have h3 : 2 ^ X.w = 2 ^ (X.w - 2) * 4 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  by_contra h
  push Not at h
  have : 2 ^ (X.w - 2) * 4 ≤ X.W * X.w := Nat.mul_le_mul h hw
  omega

theorem big_bound (X : QCtx) (hS : X.S.OK) :
    X.gb + X.ub * (4 * X.Mx + 1) + 32 * (X.JJ * X.KK * X.LL + X.cs.length + X.JJ) + X.JJ +
      X.KK + X.LL + X.TT + 2 * X.Rp + X.n + X.KK * X.LL + 200 < 2 ^ (X.w - 1) ∧ 16 ≤ X.w := by
  obtain ⟨h1, hw⟩ := poly_bound X hS
  have h2 := W_bound X (by omega)
  have e1 : 2 ^ (X.w - 2) = 2 ^ (X.w - 3) * 2 := by
    rw [← pow_succ]; congr 1; omega
  have e2 : 2 ^ (X.w - 1) = 2 ^ (X.w - 2) * 2 := by
    rw [← pow_succ]; congr 1; omega
  refine ⟨?_, hw⟩
  unfold QCtx.gb
  omega


theorem storedWords_eq (X : QCtx) (hw : 0 < X.w) :
    storedWords X.w (storedLength X.mP) = X.W := by
  have hL : storedLength X.mP = X.W * X.w := X.hsto.1
  rw [hL]; unfold storedWords
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm]; omega
  · rw [Nat.succ_mul]; omega

theorem z0e (X : QCtx) (k : ℕ) : X.Z0.e k = (X.m0 (k : ℤ)).toInt := rfl

theorem z0e_stored (X : QCtx) (hw : 0 < X.w) (a : ℕ) (ha : a < X.W) :
    X.Z0.e (a + 1) = (iv X.w (X.ws.getD a 0)).toInt := by
  rw [z0e]
  congr 1
  have hW := storedWords_eq X hw
  have hL : storedLength X.mP = X.W * X.w := X.hsto.1
  unfold QCtx.m0 queryMemory
  push_cast
  rw [if_neg (by omega), if_neg (by omega), if_pos (by rw [hW]; omega)]
  have ht : ((a : ℤ) + 1).toNat - 1 = a := by omega
  have h2 : X.mP ((a : ℤ) + 1) = iv X.w (X.ws.getD a 0) := X.hsto.2 a ha
  rw [ht, h2]
  have hlt : (BitVec.ofInt X.w (X.ws.getD a 0)).toNat < 2 ^ (storedLength X.mP - a * X.w) := by
    refine lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by norm_num) ?_)
    rw [hL]
    have : (a + 1) * X.w ≤ X.W * X.w := Nat.mul_le_mul_right _ ha
    rw [Nat.succ_mul] at this
    omega
  rw [Nat.mod_eq_of_lt hlt, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem z0e_query (X : QCtx) (hw : 0 < X.w) (j : ℕ) :
    X.Z0.e (X.W + 1 + j) = (iv X.w (X.qi.getD j 0)).toInt := by
  rw [z0e]
  congr 1
  have hW := storedWords_eq X hw
  unfold QCtx.m0 queryMemory
  push_cast
  rw [if_neg (by omega), if_neg (by omega), if_neg (by rw [hW]; omega), hW]
  have ht : ((X.W : ℤ) + 1 + j).toNat - 1 - X.W = j := by omega
  rw [ht]

theorem qi_length (X : QCtx) : X.qi.length = 3 + X.as'.length + X.bs'.length + X.cs.length := by
  simp [QCtx.qi, queryInput]; ring

theorem z0e_fresh (X : QCtx) (hw : 0 < X.w) (k : ℕ) (hk : X.gb ≤ k) : X.Z0.e k = 0 := by
  have : k = X.W + 1 + (k - X.W - 1) := by unfold QCtx.gb at hk; omega
  rw [this, z0e_query X hw]
  have hq := qi_length X
  rw [List.getD_eq_default _ _ (by unfold QCtx.gb at hk; omega)]
  simp

theorem toInt_small {w : ℕ} (hw : 0 < w) {x : ℤ} (h : |x| < 2 ^ (w - 1)) : (iv w x).toInt = x :=
  toInt_iv' hw (by linarith [neg_abs_le x]) (lt_of_le_of_lt (le_abs_self x) h)


open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param
  RecoveryStorage3SUM.FN RS3_RR RecoveryStorage3SUM.QR

theorem getD_flatMap {α β : Type} (l : List α) (f : α → List β) (d : β) :
    ∀ (j : ℕ) (hj : j < l.length) (x : ℕ), x < (f l[j]).length →
      (l.flatMap f).getD (((l.map (fun a => (f a).length)).take j).sum + x) d = (f l[j]).getD x d ∧
      ((l.map (fun a => (f a).length)).take j).sum + (f l[j]).length ≤ (l.flatMap f).length := by
  induction l with
  | nil => intro j hj; simp at hj
  | cons a l ih =>
    intro j hj x hx
    rcases j with _ | j
    · simp only [List.take_zero, List.sum_nil, zero_add, List.flatMap_cons, List.getElem_cons_zero]
      simp only [List.getElem_cons_zero] at hx
      refine ⟨List.getD_append _ _ _ _ hx, by simp⟩
    · simp only [List.length_cons] at hj
      have hj' : j < l.length := by omega
      simp only [List.getElem_cons_succ] at hx ⊢
      obtain ⟨h1, h2⟩ := ih j hj' x hx
      simp only [List.map_cons, List.take_succ_cons, List.sum_cons, List.flatMap_cons,
        List.length_append]
      refine ⟨?_, by omega⟩
      rw [List.getD_append_right _ _ _ _ (by omega)]
      rw [show (f a).length + ((l.map (fun a => (f a).length)).take j).sum + x - (f a).length =
        ((l.map (fun a => (f a).length)).take j).sum + x by omega]
      exact h1

def keys (K L : ℕ) : List (Fin K × Fin L) :=
  (List.finRange K).flatMap fun k => (List.finRange L).map fun i => (k, i)

theorem keys_length (K L : ℕ) : (keys K L).length = K * L := by
  simp [keys, List.length_flatMap, List.sum_replicate]

theorem flatMap_keys {β : Type} (K L : ℕ) (g : Fin K → Fin L → List β) :
    (List.finRange K).flatMap (fun k => (List.finRange L).flatMap (g k)) =
      (keys K L).flatMap (fun ki => g ki.1 ki.2) := by
  simp only [keys, List.flatMap_assoc, List.flatMap_map]

theorem map_keys {β : Type} (K L : ℕ) (g : Fin K × Fin L → β) :
    (keys K L).map g = (List.finRange K).flatMap (fun k => (List.finRange L).map fun i => g (k, i)) := by
  simp only [keys, List.map_flatMap, List.map_map]; rfl

section okData
variable (X : QCtx) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
  (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ)

noncomputable def pentry (j : Fin X.JJ) (ki : Fin X.KK × Fin X.LL) : List ℤ :=
  ((prt X runs j ki.1 ki.2).card : ℤ) :: (prt X runs j ki.1 ki.2).sort (· ≤ ·)
noncomputable def tentry (j : Fin X.JJ) (ki : Fin X.KK × Fin X.LL) : List ℤ :=
  ((tbl X Rl runs dr j ki.1 ki.2).length : ℤ) :: tbl X Rl runs dr j ki.1 ki.2
noncomputable def blk (j : Fin X.JJ) : List ℤ :=
  [((runs j).1 : ℤ)] ++ (keys X.KK X.LL).flatMap (pentry X runs j) ++
    (keys X.KK X.LL).flatMap (tentry X Rl runs dr j)

theorem plens_eq (j : Fin X.JJ) :
    plens X runs j = (keys X.KK X.LL).map (fun ki => (pentry X runs j ki).length) := by
  rw [map_keys]; unfold plens pentry
  simp [Finset.length_sort, add_comm]

theorem tlens_eq (j : Fin X.JJ) :
    tlens X Rl runs dr j = (keys X.KK X.LL).map (fun ki => (tentry X Rl runs dr j ki).length) := by
  rw [map_keys]; unfold tlens tentry
  simp [add_comm]

theorem blk_length (j : Fin X.JJ) : (blk X Rl runs dr j).length = runLen X Rl runs dr j := by
  unfold blk runLen
  simp only [List.length_append, List.length_singleton, List.length_flatMap, plens_eq, tlens_eq]

theorem ws_ok (hst : X.st = .ok Rl runs dr) :
    X.ws = [2, (X.as.length : ℤ), (X.JJ : ℤ), (X.KK : ℤ), (X.LL : ℤ), (X.TT : ℤ),
      (Rl.length : ℤ)] ++ (Bsort X ++ (Rl ++ (List.finRange X.JJ).flatMap (blk X Rl runs dr))) := by
  unfold QCtx.ws
  rw [hst]
  simp only [RecoveryStorage3SUM.Variant.storedWords, List.append_assoc]
  congr 3
  unfold blk pentry tentry prt tbl
  congr 1; funext j
  rw [flatMap_keys, flatMap_keys]
  simp only [List.cons_append, List.nil_append]

theorem bsort_length : (Bsort X).length = X.bs.toFinset.card := Finset.length_sort _

theorem ws_run (hst : X.st = .ok Rl runs dr) (j : Fin X.JJ) (x : ℕ)
    (hx : x < runLen X Rl runs dr j) :
    X.ws.getD (runStart X Rl runs dr j + x) 0 = (blk X Rl runs dr j).getD x 0 ∧
      runStart X Rl runs dr j + runLen X Rl runs dr j ≤ X.W := by
  have hl : (List.finRange X.JJ).map (fun a => (blk X Rl runs dr a).length) =
      (List.finRange X.JJ).map (runLen X Rl runs dr) := by
    congr 1; funext a; exact blk_length X Rl runs dr a
  have hj : (j : ℕ) < (List.finRange X.JJ).length := by simp
  have hfj : (List.finRange X.JJ)[(j : ℕ)] = j := by simp
  have H := getD_flatMap (List.finRange X.JJ) (blk X Rl runs dr) 0 j hj x
    (by rw [hfj, blk_length]; exact hx)
  rw [hl, hfj, blk_length] at H
  unfold QCtx.W
  rw [ws_ok X Rl runs dr hst]
  unfold runStart
  have hb := bsort_length X
  simp only [List.length_append, List.length_cons, List.length_nil, hb]
  constructor
  · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _
      (by simp; omega), List.getD_append_right _ _ _ _ (by simp; omega)]
    simp only [List.length_cons, List.length_nil, hb]
    rw [← H.1]; congr 1; omega
  · have := H.2; omega

end okData


open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.QR


theorem ub_pos (X : QCtx) : 0 < X.ub := by unfold QCtx.ub; omega

theorem cell_inj (X : QCtx) (k m m' : ℕ) (h : X.cell k m = X.cell k m') : m = m' := by
  unfold QCtx.cell at h
  exact Nat.eq_of_mul_eq_mul_left (ub_pos X) (by omega)

theorem cell_ne (X : QCtx) {k k' : ℕ} (m m' : ℕ) (hk : k < X.ub) (hk' : k' < X.ub) (h : k ≠ k') :
    X.cell k m ≠ X.cell k' m' := by
  unfold QCtx.cell; intro heq
  have h1 : k + X.ub * m = k' + X.ub * m' := by omega
  have h2 := congrArg (· % X.ub) h1
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk'] at h2
  exact h h2

theorem cell_ge (X : QCtx) (k m : ℕ) : X.gb ≤ X.cell k m := by unfold QCtx.cell; omega

theorem cell_cast (X : QCtx) (k m : ℕ) :
    ((X.cell k m : ℕ) : ℤ) = (m : ℤ) * X.ub + (X.gb + k) := by
  unfold QCtx.cell; push_cast; ring

theorem gRun_lt (X : QCtx) {j : ℕ} (hj : j < X.JJ) : X.gRun j + 2 ≤ X.ub := by
  unfold QCtx.gRun QCtx.ub
  have : j * (2 + X.cs.length * X.KK * X.LL) + (2 + X.cs.length * X.KK * X.LL) ≤
      X.JJ * (2 + X.cs.length * X.KK * X.LL) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
  omega

theorem tg0_lt (X : QCtx) {j i : ℕ} (hj : j < X.JJ) (hi : i < X.cs.length) :
    tg0 X j i + X.KK * X.LL < X.ub := by
  unfold tg0 QCtx.gRun QCtx.ub
  have h1 : i * X.KK * X.LL + X.KK * X.LL ≤ X.cs.length * X.KK * X.LL := by
    have : (i + 1) * X.KK * X.LL ≤ X.cs.length * X.KK * X.LL :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hi)
    rw [Nat.succ_mul, Nat.add_mul] at this; exact this
  have : j * (2 + X.cs.length * X.KK * X.LL) + (2 + X.cs.length * X.KK * X.LL) ≤
      X.JJ * (2 + X.cs.length * X.KK * X.LL) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
  omega

theorem tg0_ge (X : QCtx) (j i : ℕ) : X.gRun j + 2 ≤ tg0 X j i := by unfold tg0; omega

theorem gRun_ge (X : QCtx) (j : ℕ) : 4 ≤ X.gRun j := by unfold QCtx.gRun; omega


theorem llist_frame (e e' : ℕ → ℤ) (nx : ℕ → ℕ) : ∀ f h,
    (∀ u ∈ llist e nx h f, e' (nx u) = e (nx u)) → llist e' nx h f = llist e nx h f := by
  intro f
  induction f with
  | zero => intro h _; rfl
  | succ f ih =>
    intro h hf
    simp only [llist] at hf ⊢
    split_ifs with h0
    · rfl
    · rw [if_neg h0] at hf
      have h1 := hf _ List.mem_cons_self
      rw [h1, ih _ (fun u hu => hf u (List.mem_cons_of_mem _ hu))]


section frames

variable (X : QCtx) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
  (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ)

theorem varsOK_fr (g : ℕ) {Z Z' : ZS} (h : VarsOK X Rl g Z)
    (hv : ∀ y : Fin NV, (y : ℕ) < 14 → Z'.v y = Z.v y) (hg : Z'.v vGK = g) : VarsOK X Rl g Z' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, -⟩ := h
  exact ⟨by rw [hv vN (by decide)]; exact h1, by rw [hv vW (by decide)]; exact h2,
    by rw [hv vQB (by decide)]; exact h3, by rw [hv vNA (by decide)]; exact h4,
    by rw [hv vNB (by decide)]; exact h5, by rw [hv vNC (by decide)]; exact h6,
    by rw [hv vJJ (by decide)]; exact h7, by rw [hv vKK (by decide)]; exact h8,
    by rw [hv vLL (by decide)]; exact h9, by rw [hv vTT (by decide)]; exact h10,
    by rw [hv vSS (by decide)]; exact h11, by rw [hv vMX (by decide)]; exact h12,
    by rw [hv vGB (by decide)]; exact h13, by rw [hv vUB (by decide)]; exact h14, hg⟩

theorem memOK_fr (g : ℕ) {e e' : ℕ → ℤ} {a a' : Fin NA → ℕ → ℤ}
    (h : MemOK X Rl runs dr g e a)
    (hlo : ∀ q, q < X.gb → e' q = e q)
    (hreg : ∀ k m, (k < 3 ∨ g ≤ k) → e' (X.cell k m) = e (X.cell k m))
    (ha0 : a' aOFFP = a aOFFP) (ha1 : a' aOFFT = a aOFFT) (ha2 : a' aPR = a aPR) :
    MemOK X Rl runs dr g e' a' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨fun k hk hk' => (hlo k hk').trans (h1 k hk hk'), fun j => by rw [ha2]; exact h2 j,
    fun j k i => by rw [ha0, ha1]; exact h3 j k i, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_,
    fun k hk hk' m => by rw [hreg k m (Or.inr hk)]; exact h7 k hk hk' m, h8⟩
  · rw [hreg 0 _ (Or.inl (by decide))]; exact h4 v hv
  · rw [hreg 1 _ (Or.inl (by decide))]; exact h5 v hv
  · rw [hreg 2 _ (Or.inl (by decide))]; exact h6 v hv

theorem memOK_mono {g g' : ℕ} {e : ℕ → ℤ} {a : Fin NA → ℕ → ℤ} (h : MemOK X Rl runs dr g e a)
    (hg : g ≤ g') (hg' : g' ≤ X.ub) : MemOK X Rl runs dr g' e a := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, fun k hk hk' m => h7 k (by omega) hk' m, hg'⟩

theorem bitOK_fr {e e' : ℕ → ℤ} (h : BitOK X Rl e)
    (hreg : ∀ k m, k < 3 → e' (X.cell k m) = e (X.cell k m)) : BitOK X Rl e' := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨fun v hv => by rw [hreg 0 _ (by decide)]; exact h1 v hv,
    fun v hv => by rw [hreg 1 _ (by decide)]; exact h2 v hv,
    fun v hv => by rw [hreg 2 _ (by decide)]; exact h3 v hv⟩

theorem bk_fr (j : ℕ) {e e' : ℕ → ℤ} (h : Bk X runs j e)
    (hreg : ∀ m, e' (X.cell (X.gRun j) m) = e (X.cell (X.gRun j) m)) : Bk X runs j e' := by
  intro hj ρ hρ
  obtain ⟨h1, h2⟩ := h hj ρ hρ
  refine ⟨?_, by rw [hreg]; exact h2⟩
  rw [hreg, llist_frame e e' _ _ _ (fun u _ => hreg _)]
  exact h1

theorem cg_fr (j : ℕ) {e e' : ℕ → ℤ} (h : Cg X runs j e)
    (hreg : ∀ m, e' (X.cell (X.gRun j + 1) m) = e (X.cell (X.gRun j + 1) m)) : Cg X runs j e' :=
  fun hj r hr => by rw [hreg]; exact h hj r hr

theorem stampBd_fr (s : ℕ) {e e' : ℕ → ℤ} (h : StampBd X s e)
    (hreg : ∀ m, e' (X.cell 3 m) = e (X.cell 3 m)) : StampBd X s e' :=
  fun m => by rw [hreg]; exact h m

def TV (y : Fin NV) : Prop :=
  (y : ℕ) = 17 ∨ (y : ℕ) = 19 ∨ (y : ℕ) = 20 ∨ (y : ℕ) = 22 ∨ (y : ℕ) = 23 ∨ (y : ℕ) = 24 ∨
    (y : ℕ) = 25 ∨ (y : ℕ) = 31 ∨ (y : ℕ) = 32 ∨ (y : ℕ) = 39

theorem tcom_fr (j : Fin X.JJ) (i : ℕ) {Z Z' : ZS} (h : TCom X Rl runs dr j i Z)
    (hv : ∀ y : Fin NV, TV y → Z'.v y = Z.v y)
    (hreg : ∀ k m, (k < 4 ∨ k = X.gRun j ∨ k = X.gRun j + 1) → Z'.e (X.cell k m) = Z.e (X.cell k m))
    (ha : Z'.a aANS = Z.a aANS) : TCom X Rl runs dr j i Z' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  have v : ∀ y : Fin NV, TV y → Z'.v y = Z.v y := hv
  refine ⟨stampBd_fr X _ h1 (fun m => hreg 3 m (Or.inl (by decide))),
    fun i' hi' => by rw [ha]; exact h2 i' hi',
    by rw [v vJ (by unfold TV; decide)]; exact h3, by rw [v vONE (by unfold TV; decide)]; exact h4,
    bk_fr X runs j h5 (fun m => hreg _ m (Or.inr (Or.inl rfl))),
    cg_fr X runs j h6 (fun m => hreg _ m (Or.inr (Or.inr rfl))),
    by rw [v vI (by unfold TV; decide)]; exact h7, by rw [v vONE2 (by unfold TV; decide)]; exact h8,
    bitOK_fr X Rl h9 (fun k m hk => hreg k m (Or.inl (by omega))),
    by rw [v vC (by unfold TV; decide)]; exact h10, by rw [v vP (by unfold TV; decide)]; exact h11,
    by rw [v vR (by unfold TV; decide)]; exact h12, by rw [v vGW (by unfold TV; decide)]; exact h13,
    by rw [v vMW (by unfold TV; decide)]; exact h14, by rw [v vKL (by unfold TV; decide)]; exact h15⟩

theorem discList_fr (D : Finset ℤ) {Z Z' : ZS} (h : DiscList D Z) (hv : Z'.v vND = Z.v vND)
    (ha : ∀ t, Z'.a aDISC t = Z.a aDISC t) : DiscList D Z' := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  exact ⟨l, h1, h2, by rw [hv]; exact h3, fun t ht => by rw [ha]; exact h4 t ht⟩

theorem marks_fr (g : ℕ) (D : Finset ℤ) {e e' : ℕ → ℤ} (h : Marks X g D e)
    (hreg : ∀ m, e' (X.cell g m) = e (X.cell g m)) : Marks X g D e' :=
  fun m => by rw [hreg]; exact h m

theorem freshTo_fr (g g₁ : ℕ) {e e' : ℕ → ℤ} (h : FreshTo X g g₁ e)
    (hreg : ∀ k m, g ≤ k → k < g₁ → e' (X.cell k m) = e (X.cell k m)) : FreshTo X g g₁ e' :=
  fun k hk hk' m => by rw [hreg k m hk hk']; exact h k hk hk' m

end frames




open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.QR

theorem prod_get {α β : Type} (l2 : List β) : ∀ (l1 : List α) (x : ℕ),
    (l1.flatMap fun a => l2.map fun b => (a, b))[x]? =
      (l1[x / l2.length]?).bind fun a => (l2[x % l2.length]?).map fun b => (a, b) := by
  rcases Nat.eq_zero_or_pos l2.length with h0 | hm
  · have : l2 = [] := List.eq_nil_of_length_eq_zero h0
    subst this; intro l1 x; simp
  intro l1
  induction l1 with
  | nil => intro x; simp
  | cons a l ih =>
    intro x
    rw [List.flatMap_cons]
    by_cases hx : x < l2.length
    · rw [List.getElem?_append_left (by simpa using hx), Nat.div_eq_of_lt hx, Nat.mod_eq_of_lt hx]
      simp
    · push Not at hx
      rw [List.getElem?_append_right (by simpa using hx), List.length_map, ih]
      have e1 : x / l2.length = (x - l2.length) / l2.length + 1 := by
        rw [← Nat.sub_add_cancel hx, Nat.add_div_right _ hm]; simp
      have e2 : x % l2.length = (x - l2.length) % l2.length := by
        conv_lhs => rw [← Nat.sub_add_cancel hx]
        simp
      rw [e1, e2]; simp

theorem keys_get (K L : ℕ) (k : Fin K) (i : Fin L) :
    (keys K L)[(k : ℕ) * L + i]? = some (k, i) := by
  have hL : 0 < L := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  unfold keys
  have := prod_get (List.finRange L) (List.finRange K) ((k : ℕ) * L + i)
  simp only [List.length_finRange] at this
  have e1 : ((k : ℕ) * L + i) / L = k := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt i.isLt]; simp
  have e2 : ((k : ℕ) * L + i) % L = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  have h' : ((List.finRange K).flatMap fun k => (List.finRange L).map fun i => (k, i)) =
      ((List.finRange K).flatMap fun a => (List.finRange L).map fun b => (a, b)) := rfl
  rw [this, e1, e2]; simp

theorem partPairs_get (P B : Finset ℤ) (x : ℕ) (hx : x < P.card * B.card) :
    (partPairs P B)[x]? = some ((P.sort (· ≤ ·)).getD (x / B.card) 0,
      (B.sort (· ≤ ·)).getD (x % B.card) 0) ∧ x / B.card < P.card ∧ x % B.card < B.card := by
  have hB : 0 < B.card := by
    rcases Nat.eq_zero_or_pos B.card with h | h
    · rw [h] at hx; simp at hx
    · exact h
  have h1 : x / B.card < P.card := (Nat.div_lt_iff_lt_mul hB).mpr hx
  have h2 : x % B.card < B.card := Nat.mod_lt _ hB
  refine ⟨?_, h1, h2⟩
  unfold partPairs
  rw [prod_get, Finset.length_sort]
  have h1' : x / B.card < (P.sort (· ≤ ·)).length := by rw [Finset.length_sort]; exact h1
  have h2' : x % B.card < (B.sort (· ≤ ·)).length := by rw [Finset.length_sort]; exact h2
  rw [List.getElem?_eq_getElem h1', List.getElem?_eq_getElem h2', List.getD_eq_getElem _ _ h1',
    List.getD_eq_getElem _ _ h2']
  rfl

theorem partPairs_none (P B : Finset ℤ) (x : ℕ) (hx : P.card * B.card ≤ x) :
    (partPairs P B)[x]? = none := by
  apply List.getElem?_eq_none
  unfold partPairs
  simp [List.length_flatMap, Finset.length_sort, List.sum_replicate]
  linarith [hx, mul_comm P.card B.card]


section okData
variable (X : QCtx) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
  (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ)

theorem part_entry (hst : X.st = .ok Rl runs dr) (j : Fin X.JJ) (k : Fin X.KK) (i : Fin X.LL)
    (x : ℕ) (hx : x < 1 + (prt X runs j k i).card) :
    X.ws.getD (partStart X Rl runs dr j k i + x) 0 = (pentry X runs j (k, i)).getD x 0 ∧
      partStart X Rl runs dr j k i + 1 + (prt X runs j k i).card ≤ X.W := by
  set u := (k : ℕ) * X.LL + i with hu
  have hg := keys_get X.KK X.LL k i
  rw [← hu] at hg
  have hk : u < (keys X.KK X.LL).length := by
    by_contra hc; push Not at hc; rw [List.getElem?_eq_none hc] at hg; simp at hg
  have hku : (keys X.KK X.LL)[u] = (k, i) := by
    rw [List.getElem?_eq_getElem hk] at hg; simpa using hg
  have hlen : (pentry X runs j (k, i)).length = 1 + (prt X runs j k i).card := by
    simp [pentry, Finset.length_sort, add_comm]
  have H := getD_flatMap (keys X.KK X.LL) (pentry X runs j) 0 u hk x (by rw [hku, hlen]; exact hx)
  rw [← plens_eq, hku, hlen] at H
  have hPF : ((plens X runs j).take u).sum + (1 + (prt X runs j k i).card) ≤ (plens X runs j).sum := by
    have := H.2; rw [List.length_flatMap, ← plens_eq] at this; exact this
  have hrl : runLen X Rl runs dr j = 1 + (plens X runs j).sum + (tlens X Rl runs dr j).sum := rfl
  have hlt : 1 + ((plens X runs j).take u).sum + x < runLen X Rl runs dr j := by omega
  obtain ⟨h1, h2⟩ := ws_run X Rl runs dr hst j _ hlt
  have hps : partStart X Rl runs dr j k i = runStart X Rl runs dr j + 1 + ((plens X runs j).take u).sum := rfl
  refine ⟨?_, by omega⟩
  rw [hps, show runStart X Rl runs dr j + 1 + ((plens X runs j).take u).sum + x =
    runStart X Rl runs dr j + (1 + ((plens X runs j).take u).sum + x) by ring, h1]
  unfold blk
  rw [List.append_assoc, List.getD_append_right _ _ _ _ (by simp; omega)]
  simp only [List.length_singleton]
  rw [List.getD_append _ _ _ _ (by rw [List.length_flatMap, ← plens_eq]; omega)]
  rw [show 1 + ((plens X runs j).take u).sum + x - 1 = ((plens X runs j).take u).sum + x by omega]
  rw [← H.1]

end okData

theorem prt_sub (X : QCtx) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (j : Fin X.JJ) (k : Fin X.KK) (i : Fin X.LL) : prt X runs j k i ⊆ X.as.toFinset := by
  intro v hv
  unfold prt part at hv
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and] at hv
  obtain ⟨a, -, rfl⟩ := hv
  exact a.2

theorem prt_card (X : QCtx) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (j : Fin X.JJ) (k : Fin X.KK) (i : Fin X.LL) : (prt X runs j k i).card ≤ X.n := by
  have h1 := Finset.card_le_card (prt_sub X runs j k i)
  have h2 := List.toFinset_card_le X.as
  have h3 := X.hleg.as_length
  omega

theorem prt_bound (X : QCtx) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (j : Fin X.JJ) (k : Fin X.KK) (i : Fin X.LL) (v : ℤ) (hv : v ∈ prt X runs j k i) :
    |v| ≤ X.Mx := by
  have h1 := prt_sub X runs j k i hv
  rw [List.mem_toFinset] at h1
  have hb := X.hleg.as_bounded _ h1
  unfold PolyBounded at hb
  unfold QCtx.Mx; push_cast; exact hb

theorem sort_getD_mem (P : Finset ℤ) (t : ℕ) (ht : t < P.card) : (P.sort (· ≤ ·)).getD t 0 ∈ P := by
  rw [List.getD_eq_getElem _ _ (by rw [Finset.length_sort]; exact ht)]
  exact (Finset.mem_sort _).mp (List.getElem_mem _)


theorem p_mem (X : QCtx) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ) (hst : X.st = .ok Rl runs dr) (j : Fin X.JJ) :
    Nat.Prime (runs j).1 ∧ X.Rp ≤ (runs j).1 ∧ (runs j).1 < 2 * X.Rp := by
  have hwf := X.hwf
  rw [hst] at hwf
  have h := hwf.2.2.2.2.1 j
  simp only [RecoveryStorage3SUM.Param.passingAttemptsP, Finset.mem_filter,
    RecoveryStorage3SUM.Param.attemptSpaceP, Finset.mem_product,
    RecoveryStorage3SUM.Param.primeSpaceP, Finset.mem_Ico] at h
  exact ⟨h.1.1.2, h.1.1.1.1, h.1.1.1.2⟩



theorem fnQuery_spec (N T D : ℕ) (f : ℕ → ℕ) (dr : ℕ → ℕ) (y x : ℕ)
    (h : RecoveryStorage3SUM.FN.fnQuery N T D f dr y = some x) : x < N ∧ f x = y := by
  unfold RecoveryStorage3SUM.FN.fnQuery at h
  split_ifs at h
  · unfold RecoveryStorage3SUM.FN.rainbowQuery at h
    have hm := List.mem_of_mem_head? h
    rw [List.mem_flatMap] at hm
    obtain ⟨i, -, hi⟩ := hm
    rw [List.mem_filterMap] at hi
    obtain ⟨j, -, hj⟩ := hi
    unfold RecoveryStorage3SUM.FN.colQuery at hj
    simp only at hj
    split_ifs at hj with h1 h2
    · cases hj; exact h2
  · unfold RecoveryStorage3SUM.FN.tableQuery at h
    have hm := List.mem_of_mem_head? h
    rw [List.mem_filter, List.mem_range] at hm
    exact ⟨hm.1, by simpa using hm.2⟩

theorem kl_inj (L : ℕ) (k k' i i' : ℕ) (hi : i < L) (hi' : i' < L) (h : k * L + i = k' * L + i') :
    k = k' ∧ i = i' := by
  have hL : 0 < L := lt_of_le_of_lt (Nat.zero_le _) hi
  have e1 : (k * L + i) / L = k := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hi]; simp
  have e2 : (k' * L + i') / L = k' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hi']; simp
  have hk : k = k' := by rw [← e1, ← e2, h]
  subst hk
  exact ⟨rfl, by omega⟩

section okData
variable (X : QCtx) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
  (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ)

theorem mem_discK (j : Fin X.JJ) (r n : ℕ) (v : ℤ) : v ∈ discK X Rl runs dr j r n ↔
    ∃ (k : Fin X.KK) (i : Fin X.LL), (k : ℕ) * X.LL + i < n ∧ v ∈ discOne X Rl runs dr j r k i := by
  unfold discK
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, i, h⟩
    split_ifs at h with hc
    · exact ⟨k, i, hc, h⟩
    · simp at h
  · rintro ⟨k, i, hc, h⟩
    exact ⟨k, i, by rw [if_pos hc]; exact h⟩

theorem discK_succ (j : Fin X.JJ) (r u : ℕ) (k : Fin X.KK) (i : Fin X.LL)
    (hu : (k : ℕ) * X.LL + i = u) :
    discK X Rl runs dr j r (u + 1) = discK X Rl runs dr j r u ∪ discOne X Rl runs dr j r k i := by
  ext v
  rw [Finset.mem_union, mem_discK, mem_discK]
  constructor
  · rintro ⟨k', i', hc, h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc | hc
    · exact Or.inl ⟨k', i', hc, h⟩
    · right
      rw [← hu] at hc
      obtain ⟨h1, h2⟩ := kl_inj X.LL _ _ _ _ i'.isLt i.isLt hc
      have : k' = k := Fin.ext h1
      have : i' = i := Fin.ext h2
      subst k' i'; exact h
  · rintro (⟨k', i', hc, h⟩ | h)
    · exact ⟨k', i', by omega, h⟩
    · exact ⟨k, i, by omega, h⟩

theorem discOne_card (j : Fin X.JJ) (r : ℕ) (k : Fin X.KK) (i : Fin X.LL) :
    (discOne X Rl runs dr j r k i).card ≤ 1 := by
  unfold discOne
  split
  · simp
  · split_ifs
    · split <;> simp
    · simp

theorem discK_card (j : Fin X.JJ) (r n : ℕ) : (discK X Rl runs dr j r n).card ≤ X.KK * X.LL := by
  unfold discK
  refine (Finset.card_biUnion_le).trans ?_
  have h1 : ∀ k : Fin X.KK, (Finset.univ.biUnion fun i : Fin X.LL =>
      if (k : ℕ) * X.LL + i < n then discOne X Rl runs dr j r k i else ∅).card ≤ X.LL := by
    intro k
    refine (Finset.card_biUnion_le).trans ?_
    have h2 : ∀ i : Fin X.LL, (if (k : ℕ) * X.LL + i < n then discOne X Rl runs dr j r k i
        else ∅).card ≤ 1 := by
      intro i; split_ifs
      · exact discOne_card X Rl runs dr j r k i
      · simp
    calc _ ≤ ∑ _i : Fin X.LL, 1 := Finset.sum_le_sum fun i _ => h2 i
      _ = X.LL := by simp
  calc _ ≤ ∑ _k : Fin X.KK, X.LL := Finset.sum_le_sum fun k _ => h1 k
    _ = X.KK * X.LL := by simp

theorem discOne_none (j : Fin X.JJ) (r : ℕ) (k : Fin X.KK) (i : Fin X.LL)
    (h : RecoveryStorage3SUM.Variant.invOf X.cfg X.as.length X.bs.toFinset Rl.toFinset runs dr j k i r
      = none) : discOne X Rl runs dr j r k i = ∅ := by
  unfold discOne; rw [h]

theorem discOne_some (j : Fin X.JJ) (r : ℕ) (k : Fin X.KK) (i : Fin X.LL) (x : ℕ)
    (hr : r < (runs j).1)
    (h : RecoveryStorage3SUM.Variant.invOf X.cfg X.as.length X.bs.toFinset Rl.toFinset runs dr j k i r
      = some x) :
    x < (prt X runs j k i).card * X.bs.toFinset.card ∧
      discOne X Rl runs dr j r k i =
        {((prt X runs j k i).sort (· ≤ ·)).getD (x / X.bs.toFinset.card) 0} := by
  have hq := fnQuery_spec _ _ _ _ _ _ _ h
  have hpm : paddedMap (part ((runs j).2 k) i) X.bs.toFinset Rl.toFinset (runs j).1 x = r := hq.2
  have hP : part ((runs j).2 k) i = prt X runs j k i := rfl
  rw [hP] at hpm
  have hxc : x < (prt X runs j k i).card * X.bs.toFinset.card := by
    by_contra hc
    push Not at hc
    have := partPairs_none _ _ x hc
    unfold paddedMap at hpm
    rw [this] at hpm
    simp only at hpm
    omega
  refine ⟨hxc, ?_⟩
  obtain ⟨hpp, -, -⟩ := partPairs_get _ _ x hxc
  unfold discOne
  rw [h]
  simp only
  rw [if_pos (by rw [hP]; exact hpm), hP, hpp]

end okData

theorem marks_add (X : QCtx) (g : ℕ) (D : Finset ℤ) (e : ℕ → ℤ) (a : ℤ) (ha : |a| ≤ X.Mx)
    (hM : Marks X g D e) (haD : a ∉ D) :
    Marks X g (D ∪ {a}) (Function.update e (X.cell g (a + X.Mx).toNat) 1) := by
  intro m
  have h1 := abs_le.mp ha
  by_cases hm : m = (a + X.Mx).toNat
  · subst hm
    rw [Function.update_self, if_pos]
    rw [Finset.mem_union, Finset.mem_singleton]; right; omega
  · rw [Function.update_of_ne (fun h => hm (cell_inj X g _ _ h)), hM m]
    have : (m : ℤ) - X.Mx ≠ a := by omega
    simp [Finset.mem_union, this]

theorem discList_add (D : Finset ℤ) (Z Z' : ZS) (a : ℤ) (haD : a ∉ D) (h : DiscList D Z)
    (hv : Z'.v vND = Z.v vND + 1)
    (ha : ∀ t, Z'.a aDISC t = if t = (Z.v vND).toNat then a else Z.a aDISC t) :
    DiscList (D ∪ {a}) Z' := by
  obtain ⟨l, hn, hl, hlen, hget⟩ := h
  have haL : a ∉ l := by rw [← List.mem_toFinset, hl]; exact haD
  refine ⟨l ++ [a], ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hn, List.nodup_singleton a, ?_⟩
    intro x hx y hy; rw [List.mem_singleton] at hy; subst hy; rintro rfl; exact haL hx
  · rw [List.toFinset_append, hl]; simp
  · rw [hv, hlen]; simp
  · intro t ht
    rw [ha, hlen]
    simp only [Int.toNat_natCast]
    simp only [List.length_append, List.length_singleton] at ht
    split_ifs with h1
    · subst h1; simp
    · rw [hget t (by omega), List.getD_append _ _ _ _ (by omega)]


def vB1 : HS := seqs [.mul 56 17 31, .add 56 56 28, .aget 57 aOFFP 56,
  .udiv 59 33 0, .setc 60 1, .add 60 57 60, .add 60 60 59, .eget 60 60,
  .add 61 60 11, .add 62 14 31, .sub 62 62 28, .setc 63 1, .sub 62 62 63,
  .mul 61 61 13, .add 61 61 12, .add 61 61 62, .eget 63 61, .setc 62 0, .sub 62 62 63]
def vB2 : HS := seqs [.setc 62 1, .eset 61 62, .aset aDISC 27 60, .add 27 27 62]
def vB : HS := .seq vB1 (.ite 62 .skip vB2)
def t1bHS : HS := .ite 33 .skip vB

theorem t1bHS_free : t1bHS.CoinFree ∧ t1bHS.EvalFree := by
  simp [t1bHS, vB, vB1, vB2, seqs, HS.CoinFree, HS.EvalFree]

theorem t1bHS_cost : zcost t1bHS ≤ 200 := by
  have h := cA_le aOFFP
  have h' := cA_le aDISC
  simp only [t1bHS, vB, vB1, vB2, seqs, zcost, cC_0, cC_1] at h h' ⊢
  omega

theorem t1bHS_wv (y : Fin NV) (hy : y.val < 56) (h27 : y ≠ 27) : t1bHS.wv y = false := by
  revert y; decide

theorem t1bHS_wa (t : Fin NA) (ht : t ≠ aDISC) : t1bHS.wa t = false := by
  revert t; decide

theorem vB1_v (Y : ZS) :
    (zsl vB1 Y).v 60 = Y.e (Y.a aOFFP (Y.v 17 * Y.v 31 + Y.v 28).toNat + 1 + Y.v 33 / Y.v 0).toNat ∧
    (zsl vB1 Y).v 61 = (Y.e (Y.a aOFFP (Y.v 17 * Y.v 31 + Y.v 28).toNat + 1 + Y.v 33 / Y.v 0).toNat +
      Y.v 11) * Y.v 13 + Y.v 12 + (Y.v 14 + Y.v 31 - Y.v 28 - 1) ∧
    (zsl vB1 Y).v 62 = 0 - Y.e ((Y.e (Y.a aOFFP (Y.v 17 * Y.v 31 + Y.v 28).toNat + 1 +
      Y.v 33 / Y.v 0).toNat + Y.v 11) * Y.v 13 + Y.v 12 + (Y.v 14 + Y.v 31 - Y.v 28 - 1)).toNat ∧
    (∀ y : Fin NV, y.val < 56 → (zsl vB1 Y).v y = Y.v y) ∧ (zsl vB1 Y).e = Y.e ∧
    (zsl vB1 Y).a = Y.a := by
  refine ⟨by simp [vB1, seqs, zsl], by simp [vB1, seqs, zsl], by simp [vB1, seqs, zsl],
    fun y hy => ?_, rfl, rfl⟩
  apply zsl_v_frame
  revert y; decide

theorem vB1_zok (w : ℕ) (Y : ZS) (h1 : 0 ≤ Y.v 17 * Y.v 31 + Y.v 28)
    (h2 : Y.v 17 * Y.v 31 + Y.v 28 < 2 ^ (w - 1)) (h3 : Win w (Y.v 17 * Y.v 31 + Y.v 28).toNat)
    (h4 : 0 ≤ Y.v 33) (h5 : Y.v 33 < 2 ^ (w - 1)) (h6 : 0 ≤ Y.v 0) (h7 : Y.v 0 < 2 ^ (w - 1))
    (h8 : 0 ≤ Y.a aOFFP (Y.v 17 * Y.v 31 + Y.v 28).toNat + 1 + Y.v 33 / Y.v 0)
    (h9 : Y.a aOFFP (Y.v 17 * Y.v 31 + Y.v 28).toNat + 1 + Y.v 33 / Y.v 0 < 2 ^ (w - 1))
    (h10 : 0 ≤ (Y.e (Y.a aOFFP (Y.v 17 * Y.v 31 + Y.v 28).toNat + 1 + Y.v 33 / Y.v 0).toNat +
      Y.v 11) * Y.v 13 + Y.v 12 + (Y.v 14 + Y.v 31 - Y.v 28 - 1))
    (h11 : (Y.e (Y.a aOFFP (Y.v 17 * Y.v 31 + Y.v 28).toNat + 1 + Y.v 33 / Y.v 0).toNat +
      Y.v 11) * Y.v 13 + Y.v 12 + (Y.v 14 + Y.v 31 - Y.v 28 - 1) < 2 ^ (w - 1)) :
    zok w vB1 Y := by
  simp [vB1, seqs, zok, zsl]
  exact ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6, h7⟩, ⟨h8, h9⟩, h10, h11⟩

theorem vB2_eff (Y : ZS) :
    (zsl vB2 Y).e = Function.update Y.e (Y.v 61).toNat 1 ∧
    (∀ t, (zsl vB2 Y).a aDISC t = if t = (Y.v 27).toNat then Y.v 60 else Y.a aDISC t) ∧
    (∀ t, t ≠ aDISC → (zsl vB2 Y).a t = Y.a t) ∧
    (zsl vB2 Y).v 27 = Y.v 27 + 1 ∧
    (∀ y : Fin NV, y.val < 56 → y ≠ 27 → (zsl vB2 Y).v y = Y.v y) := by
  refine ⟨?_, fun t => ?_, fun t ht => ?_, by simp [vB2, seqs, zsl], fun y hy h27 => ?_⟩
  · funext q; simp [vB2, seqs, zsl, Function.update_apply]
  · simp [vB2, seqs, zsl]
  · funext l; simp [vB2, seqs, zsl, ht]
  · apply zsl_v_frame
    revert y; decide

theorem vB2_zok (w : ℕ) (Y : ZS) (h1 : 0 ≤ Y.v 61) (h2 : Y.v 61 < 2 ^ (w - 1)) (h3 : 0 ≤ Y.v 27)
    (h4 : Y.v 27 < 2 ^ (w - 1)) (h5 : Win w (Y.v 27).toNat) : zok w vB2 Y := by
  simp [vB2, seqs, zok, zsl]
  exact ⟨⟨h1, h2⟩, h3, h4, h5⟩

section post
variable (X : QCtx) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
  (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ)

theorem memOK_fr' (g : ℕ) {e e' : ℕ → ℤ} {a a' : Fin NA → ℕ → ℤ}
    (h : MemOK X Rl runs dr g e a)
    (hlo : ∀ q, q < X.gb → e' q = e q)
    (hreg : ∀ k m, (k < 3 ∨ g ≤ k) → k < X.ub → e' (X.cell k m) = e (X.cell k m))
    (ha0 : a' aOFFP = a aOFFP) (ha1 : a' aOFFT = a aOFFT) (ha2 : a' aPR = a aPR) :
    MemOK X Rl runs dr g e' a' := by
  have hub : 5 ≤ X.ub := by unfold QCtx.ub; omega
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨fun k hk hk' => (hlo k hk').trans (h1 k hk hk'), fun j => by rw [ha2]; exact h2 j,
    fun j k i => by rw [ha0, ha1]; exact h3 j k i, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_,
    fun k hk hk' m => by rw [hreg k m (Or.inr hk) hk']; exact h7 k hk hk' m, h8⟩
  · rw [hreg 0 _ (Or.inl (by decide)) (by omega)]; exact h4 v hv
  · rw [hreg 1 _ (Or.inl (by decide)) (by omega)]; exact h5 v hv
  · rw [hreg 2 _ (Or.inl (by decide)) (by omega)]; exact h6 v hv

theorem dinv_of (j : Fin X.JJ) (i u : ℕ) (hi : i < X.cs.length) (Z Z' : ZS)
    (hC : CInv X Rl runs dr j i u Z)
    (hv : ∀ y : Fin NV, y.val < 56 → y ≠ 27 → Z'.v y = Z.v y)
    (ha : ∀ t, t ≠ aDISC → Z'.a t = Z.a t)
    (he : ∀ q, (∀ m, q ≠ X.cell (tg0 X j i + X.KK * X.LL) m) → Z'.e q = Z.e q)
    (hMk : Marks X (tg0 X j i + X.KK * X.LL)
      (discK X Rl runs dr j (residue (runs j).1 (X.cs.getD i 0)) (u + 1)) Z'.e)
    (hDL : DiscList (discK X Rl runs dr j (residue (runs j).1 (X.cs.getD i 0)) (u + 1)) Z') :
    DInv X Rl runs dr j i (u + 1) Z' ∧ Z'.v vU = u ∧ Z'.v vONE3 = 1 := by
  obtain ⟨hV, hM, hF, -, -, hT, hU, h1, -⟩ := hC
  have hg := tg0_lt X j.isLt hi
  have hgr0 := tg0_ge X j i
  have hgr1 := gRun_ge X j
  have hne : ∀ k m, k < X.ub → k ≠ tg0 X j i + X.KK * X.LL → Z'.e (X.cell k m) = Z.e (X.cell k m) := by
    intro k m hk hkg
    exact he _ (fun m' => cell_ne X m m' hk hg hkg)
  have hlo : ∀ q, q < X.gb → Z'.e q = Z.e q := by
    intro q hq
    exact he q (fun m h => by have := cell_ge X (tg0 X j i + X.KK * X.LL) m; omega)
  have hv14 : ∀ y : Fin NV, (y : ℕ) < 14 → Z'.v y = Z.v y :=
    fun y hy => hv y (by omega) (by rintro rfl; exact absurd hy (by decide))
  refine ⟨⟨?_, ?_, ?_, hMk, hDL, ?_⟩, by rw [hv vU (by decide) (by decide)]; exact hU,
    by rw [hv vONE3 (by decide) (by decide)]; exact h1⟩
  · exact varsOK_fr X Rl _ hV hv14
      (by rw [hv vGK (by decide) (by decide)]; exact hV.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  · exact memOK_fr' X Rl runs dr _ hM hlo (fun k m hk hk' => hne k m hk' (by omega))
      (ha _ (by decide)) (ha _ (by decide)) (ha _ (by decide))
  · exact freshTo_fr X _ _ hF (fun k m hk hk' => hne k m (by omega) (by omega))
  · have hgr := tg0_ge X j i
    have hgl := gRun_lt X j.isLt
    refine tcom_fr X Rl runs dr j i hT (fun y hy => hv y ?_ ?_) ?_ (ha _ (by decide))
    · unfold TV at hy; omega
    · rintro rfl; unfold TV at hy; revert hy; decide
    · intro k m hk
      apply hne k m <;> omega

end post

theorem flat_lt (X : QCtx) (j : Fin X.JJ) (u : ℕ) (hu : u < X.KK * X.LL) :
    (j : ℕ) * (X.KK * X.LL) + u < X.JJ * X.KK * X.LL := by
  have h1 : ((j : ℕ) + 1) * (X.KK * X.LL) ≤ X.JJ * (X.KK * X.LL) :=
    Nat.mul_le_mul_right _ j.isLt
  rw [Nat.succ_mul] at h1
  rw [Nat.mul_assoc]; omega

theorem vB1_zok_of (w : ℕ) (Z : ZS) (fl O q x n Cv : ℕ) (a : ℤ)
    (hfl : Z.v 17 * Z.v 31 + Z.v 28 = fl) (hO : Z.a aOFFP fl = O) (h33 : Z.v 33 = x)
    (h0 : Z.v 0 = n) (hq : (x : ℤ) / (n : ℤ) = q) (hA : Z.e ((O : ℤ) + 1 + q).toNat = a)
    (hC : (a + Z.v 11) * Z.v 13 + Z.v 12 + (Z.v 14 + Z.v 31 - Z.v 28 - 1) = Cv)
    (b1 : Win w fl) (b2 : fl < 2 ^ (w - 1)) (b3 : x < 2 ^ (w - 1)) (b4 : n < 2 ^ (w - 1))
    (b5 : O + 1 + q < 2 ^ (w - 1)) (b6 : Cv < 2 ^ (w - 1)) : zok w vB1 Z := by
  have h2p : (2 : ℤ) ^ (w - 1) = ((2 ^ (w - 1) : ℕ) : ℤ) := by push_cast; rfl
  have hfl' : (Z.v 17 * Z.v 31 + Z.v 28).toNat = fl := by rw [hfl]; simp
  apply vB1_zok
  · rw [hfl]; positivity
  · rw [hfl, h2p]; exact_mod_cast b2
  · rw [hfl']; exact b1
  · rw [h33]; positivity
  · rw [h33, h2p]; exact_mod_cast b3
  · rw [h0]; positivity
  · rw [h0, h2p]; exact_mod_cast b4
  · rw [hfl', hO, h33, h0, hq]; positivity
  · rw [hfl', hO, h33, h0, hq, h2p]; exact_mod_cast b5
  · rw [hfl', hO, h33, h0, hq, hA, hC]; positivity
  · rw [hfl', hO, h33, h0, hq, hA, hC, h2p]; exact_mod_cast b6

set_option maxHeartbeats 400000 in
theorem some_vals (S : QSt) (hS : S.OK) (X : QCtx) (hXS : X.S = S) (Rl : List ℤ)
    (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ) (hst : X.st = .ok Rl runs dr)
    (j : Fin X.JJ) (i : ℕ) (hi : i < X.cs.length) (u : ℕ) (hu : u < X.KK * X.LL) (Z : ZS)
    (hC : CInv X Rl runs dr j i u Z) (k : Fin X.KK) (i' : Fin X.LL)
    (hku : (k : ℕ) * X.LL + i' = u) (x : ℕ)
    (hopt : RecoveryStorage3SUM.Variant.invOf X.cfg X.as.length X.bs.toFinset Rl.toFinset runs dr j k
      i' (residue (runs j).1 (X.cs.getD i 0)) = some x) (hans : Z.v vANS2 = x) :
    zok X.w vB1 Z ∧
    (zsl vB1 Z).v 60 = ((prt X runs j k i').sort (· ≤ ·)).getD (x / X.n) 0 ∧
    (zsl vB1 Z).v 61 = (X.cell (tg0 X j i + X.KK * X.LL)
      (((prt X runs j k i').sort (· ≤ ·)).getD (x / X.n) 0 + X.Mx).toNat : ℤ) ∧
    |((prt X runs j k i').sort (· ≤ ·)).getD (x / X.n) 0| ≤ X.Mx ∧
    discOne X Rl runs dr j (residue (runs j).1 (X.cs.getD i 0)) k i' =
      {((prt X runs j k i').sort (· ≤ ·)).getD (x / X.n) 0} ∧
    (X.cell (tg0 X j i + X.KK * X.LL)
      (((prt X runs j k i').sort (· ≤ ·)).getD (x / X.n) 0 + X.Mx).toNat : ℤ) < 2 ^ (X.w - 1) ∧
    0 ≤ Z.v vND ∧ Z.v vND < 2 ^ (X.w - 1) ∧ Win X.w (Z.v vND).toNat ∧
    (iv X.w (Z.v vANS2)).toInt = Z.v vANS2 := by
  have hS' : X.S.OK := hXS ▸ hS
  obtain ⟨hbig, hw16⟩ := big_bound X hS'
  have hw : 0 < X.w := by omega
  obtain ⟨hV, hM, hF, hMk, hDL, hT, hU, hONE3, -⟩ := hC
  obtain ⟨-, -, hvJ, -, -, -, -, -, -, -, -, -, -, -, hvKL⟩ := hT
  obtain ⟨hvN, -, -, -, -, -, -, -, -, -, -, hvMX, hvGB, hvUB, hvGK⟩ := hV
  obtain ⟨mlo, -, mOFF, -⟩ := hM
  have hp0 : 0 < (runs j).1 := (p_mem X Rl runs dr hst j).1.pos
  have hp2 := (p_mem X Rl runs dr hst j).2.2
  have hr : residue (runs j).1 (X.cs.getD i 0) < (runs j).1 := by
    unfold residue
    have h1 := Int.emod_lt_of_pos (X.cs.getD i 0) (by exact_mod_cast hp0 : (0 : ℤ) < (runs j).1)
    have h2 := Int.emod_nonneg (X.cs.getD i 0) (by exact_mod_cast hp0.ne' : ((runs j).1 : ℤ) ≠ 0)
    omega
  obtain ⟨hxc, hdisc⟩ := discOne_some X Rl runs dr j _ k i' x hr hopt
  have hx2p := (fnQuery_spec _ _ _ _ _ _ _ hopt).1
  have hxw : x < 2 ^ (X.w - 1) := by
    have h1 := (poly_bound X hS').1
    have h2 : 2 ^ (X.w - 1) = 2 ^ (X.w - 3) * 4 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
    have h3 : 2 * X.Rp < 2 ^ (X.w - 3) := by omega
    omega
  have hBc : X.bs.toFinset.card = X.n := by
    rw [List.toFinset_card_of_nodup X.hleg.bs_nodup, X.hleg.bs_length]
  rw [hBc] at hxc hdisc
  have hcn := prt_card X runs j k i'
  have hnp : 0 < X.n := by
    rcases Nat.eq_zero_or_pos X.n with h0 | h
    · rw [h0] at hxc; simp at hxc
    · exact h
  have hq : x / X.n < (prt X runs j k i').card := (Nat.div_lt_iff_lt_mul hnp).mpr hxc
  have hqn : (x : ℤ) / (X.n : ℤ) = ((x / X.n : ℕ) : ℤ) := by push_cast; rfl
  generalize hqd : x / X.n = q at *
  have haP := sort_getD_mem (prt X runs j k i') q hq
  have haM := prt_bound X runs j k i' _ haP
  generalize hav : ((prt X runs j k i').sort (· ≤ ·)).getD q 0 = a at *
  have hub1 : 1 ≤ X.ub := by unfold QCtx.ub; omega
  have hgW : X.W + 4 ≤ X.gb := by unfold QCtx.gb; omega
  obtain ⟨hpeq, hPW⟩ := part_entry X Rl runs dr hst j k i' (1 + q) (by omega)
  have hfl := flat_lt X j u hu
  have hflat : (flat X j k i' : ℤ) = Z.v 17 * Z.v 31 + Z.v 28 := by
    rw [hvJ, hvKL, hU]
    unfold flat
    have : ((j : ℕ) * X.KK + k) * X.LL + i' = (j : ℕ) * (X.KK * X.LL) + u := by
      rw [← hku]; ring
    rw [this]; push_cast; ring
  have hA0 : Z.a aOFFP (flat X j k i') = 1 + partStart X Rl runs dr j k i' := (mOFF j k i').1
  have hMx4 : X.Mx ≤ X.ub * (4 * X.Mx + 1) := by nlinarith
  have hA : Z.e (Z.a aOFFP (Z.v 17 * Z.v 31 + Z.v 28).toNat + 1 + Z.v 33 / Z.v 0).toNat = a := by
    rw [← hflat, Int.toNat_natCast, hA0, hans, hvN, hqn,
      show (1 + (partStart X Rl runs dr j k i' : ℤ) + 1 + (q : ℤ)).toNat =
        partStart X Rl runs dr j k i' + (1 + q) + 1 by omega,
      mlo _ (by omega) (by omega), z0e_stored X hw _ (by omega), hpeq]
    simp only [pentry, show 1 + q = q + 1 by ring, List.getD_cons_succ]
    rw [hav]
    apply toInt_small hw
    have : (X.Mx : ℤ) < 2 ^ (X.w - 1) := by exact_mod_cast (show X.Mx < 2 ^ (X.w - 1) by omega)
    linarith
  have hg := tg0_lt X j.isLt hi
  have ha' := abs_le.mp haM
  have hC61 : (a + Z.v 11) * Z.v 13 + Z.v 12 + (Z.v 14 + Z.v 31 - Z.v 28 - 1) =
      (X.cell (tg0 X j i + X.KK * X.LL) (a + X.Mx).toNat : ℤ) := by
    rw [hvMX, hvUB, hvGB, hvGK, hvKL, hU, cell_cast, Int.toNat_of_nonneg (by linarith)]
    push_cast; ring
  obtain ⟨e60, e61, -, -, -, -⟩ := vB1_v Z
  rw [hA] at e60 e61
  rw [hC61] at e61
  have hcellB : X.cell (tg0 X j i + X.KK * X.LL) (a + X.Mx).toNat < 2 ^ (X.w - 1) := by
    have h1 : (a + X.Mx).toNat ≤ 2 * X.Mx := by omega
    have h2 : X.ub * (a + X.Mx).toNat ≤ X.ub * (2 * X.Mx) := Nat.mul_le_mul_left _ h1
    have h3 : X.ub * (2 * X.Mx + 1) ≤ X.ub * (4 * X.Mx + 1) := Nat.mul_le_mul_left _ (by omega)
    have h4 : X.ub * (2 * X.Mx + 1) = X.ub * (2 * X.Mx) + X.ub := by ring
    unfold QCtx.cell; omega
  obtain ⟨l, hln, hlD, hlen, -⟩ := hDL
  have hlc : l.length ≤ X.KK * X.LL := by
    rw [← List.toFinset_card_of_nodup hln, hlD]; exact discK_card X Rl runs dr j _ u
  have hKL : X.KK * X.LL ≤ X.JJ * X.KK * X.LL := by
    have : 1 ≤ X.JJ := by have := j.isLt; omega
    calc X.KK * X.LL = 1 * (X.KK * X.LL) := by ring
      _ ≤ X.JJ * (X.KK * X.LL) := Nat.mul_le_mul_right _ this
      _ = X.JJ * X.KK * X.LL := by ring
  have h2p : (2 : ℤ) ^ (X.w - 1) = ((2 ^ (X.w - 1) : ℕ) : ℤ) := by push_cast; rfl
  refine ⟨?_, e60, e61, haM, hdisc, by rw [h2p]; exact_mod_cast hcellB, by rw [hlen]; positivity,
    by rw [hlen, h2p]; exact_mod_cast (show l.length < 2 ^ (X.w - 1) by omega),
    by rw [hlen, Int.toNat_natCast]; unfold Win; omega, ?_⟩
  · have hfl' : flat X j k i' = (j : ℕ) * (X.KK * X.LL) + u := by
      unfold flat; rw [← hku]; ring
    refine vB1_zok_of X.w Z (flat X j k i') (1 + partStart X Rl runs dr j k i') q x X.n
      (X.cell (tg0 X j i + X.KK * X.LL) (a + X.Mx).toNat) a hflat.symm (by rw [hA0]; push_cast; ring)
      hans hvN hqn ?_ hC61 ?_ ?_ hxw ?_ ?_ hcellB
    · rw [← hA, ← hflat, Int.toNat_natCast, hA0, hans, hvN, hqn]; push_cast; ring_nf
    · unfold Win; rw [hfl']; omega
    · rw [hfl']; omega
    · omega
    · omega
  · rw [hans]; apply toInt_small hw
    rw [abs_of_nonneg (by positivity), h2p]; exact_mod_cast hxw

theorem zsl_t1b_neg (Z : ZS) (h : Z.v 33 < 0) : zsl t1bHS Z = Z := by
  show (if Z.v 33 < 0 then zsl .skip Z else zsl vB Z) = Z
  rw [if_pos h]; rfl

theorem zsl_t1b_pos (Z : ZS) (h : ¬ Z.v 33 < 0) : zsl t1bHS Z =
    if (zsl vB1 Z).v 62 < 0 then zsl vB1 Z else zsl vB2 (zsl vB1 Z) := by
  show (if Z.v 33 < 0 then zsl .skip Z else zsl vB Z) = _
  rw [if_neg h]
  show (if (zsl vB1 Z).v 62 < 0 then zsl .skip (zsl vB1 Z) else zsl vB2 (zsl vB1 Z)) = _
  rfl

theorem case_none (X : QCtx) (E : Env) (Rl : List ℤ)
    (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ) (hw16 : 16 ≤ X.w)
    (j : Fin X.JJ) (i : ℕ) (hi : i < X.cs.length) (u : ℕ) (Z : ZS)
    (hC : CInv X Rl runs dr j i u Z) (k : Fin X.KK) (i' : Fin X.LL)
    (hku : (k : ℕ) * X.LL + i' = u)
    (hopt : RecoveryStorage3SUM.Variant.invOf X.cfg X.as.length X.bs.toFinset Rl.toFinset runs dr j k
      i' (residue (runs j).1 (X.cs.getD i 0)) = none) (hans : Z.v vANS2 = -1) :
    ZRuns E X.w t1bHS Z 200 (fun Z' => DInv X Rl runs dr j i (u + 1) Z' ∧ Z'.v vU = u ∧
        Z'.v vONE3 = 1) := by
  have hneg : Z.v 33 < 0 := by rw [show (33 : Fin NV) = vANS2 from rfl, hans]; norm_num
  have hzok : zok X.w t1bHS Z := by
    refine ⟨?_, by rw [if_pos hneg]; trivial⟩
    rw [show (33 : Fin NV) = vANS2 from rfl, hans]
    apply toInt_small (by omega)
    have : (1 : ℤ) < 2 ^ (X.w - 1) := by
      have : (2 : ℤ) ≤ 2 ^ (X.w - 1) := by
        calc (2 : ℤ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (X.w - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    simpa using this
  refine ZRuns.mono (zsl_runs (E := E) t1bHS Z hzok (P := fun Z' => Z' = zsl t1bHS Z) rfl)
    t1bHS_cost ?_
  rintro Z' rfl
  rw [zsl_t1b_neg Z hneg]
  have hsucc := discK_succ X Rl runs dr j (residue (runs j).1 (X.cs.getD i 0)) u k i' hku
  rw [discOne_none X Rl runs dr j _ k i' hopt, Finset.union_empty] at hsucc
  refine dinv_of X Rl runs dr j i u hi Z Z hC (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    ?_ ?_
  · rw [hsucc]; exact hC.2.2.2.1
  · rw [hsucc]; exact hC.2.2.2.2.1

set_option maxHeartbeats 400000 in
theorem case_some (S : QSt) (hS : S.OK) (X : QCtx) (hXS : X.S = S) (E : Env) (Rl : List ℤ)
    (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ) (hst : X.st = .ok Rl runs dr)
    (j : Fin X.JJ) (i : ℕ) (hi : i < X.cs.length) (u : ℕ) (hu : u < X.KK * X.LL) (Z : ZS)
    (hC : CInv X Rl runs dr j i u Z) (k : Fin X.KK) (i' : Fin X.LL)
    (hku : (k : ℕ) * X.LL + i' = u) (x : ℕ)
    (hopt : RecoveryStorage3SUM.Variant.invOf X.cfg X.as.length X.bs.toFinset Rl.toFinset runs dr j k
      i' (residue (runs j).1 (X.cs.getD i 0)) = some x) (hans : Z.v vANS2 = x) :
    ZRuns E X.w t1bHS Z 200 (fun Z' => DInv X Rl runs dr j i (u + 1) Z' ∧ Z'.v vU = u ∧
        Z'.v vONE3 = 1) := by
  obtain ⟨hz1, e60, e61, haM, hdisc, hcB, hnd0, hnd1, hndW, hr33⟩ :=
    some_vals S hS X hXS Rl runs dr hst j i hi u hu Z hC k i' hku x hopt hans
  generalize ((prt X runs j k i').sort (· ≤ ·)).getD (x / X.n) 0 = a at *
  have hsucc := discK_succ X Rl runs dr j (residue (runs j).1 (X.cs.getD i 0)) u k i' hku
  rw [hdisc] at hsucc
  have hMk := hC.2.2.2.1
  have hDL := hC.2.2.2.2.1
  generalize discK X Rl runs dr j (residue (runs j).1 (X.cs.getD i 0)) u = D at hsucc hMk hDL
  have hS' : X.S.OK := hXS ▸ hS
  have hw16 := (big_bound X hS').2
  have hw : 0 < X.w := by omega
  have hpos : ¬ Z.v 33 < 0 := by
    rw [show (33 : Fin NV) = vANS2 from rfl, hans]; push Not; positivity
  obtain ⟨-, e61'', e62, efr, ee, ea⟩ := vB1_v Z
  rw [← e61''] at e62
  have ha' := abs_le.mp haM
  set m := (a + X.Mx).toNat with hm
  set g := tg0 X j i + X.KK * X.LL with hg
  have e61' : (zsl vB1 Z).v 61 = ((X.cell g m : ℕ) : ℤ) := e61
  have hflag : Z.e (X.cell g m) = if a ∈ D then 1 else 0 := by
    rw [hMk m]
    have : (m : ℤ) - X.Mx = a := by rw [hm]; omega
    rw [this]
  rw [e61', Int.toNat_natCast, hflag] at e62
  set Y2 := zsl vB1 Z with hY2
  have h62r : (iv X.w (Y2.v 62)).toInt = Y2.v 62 := by
    rw [e62]; apply toInt_small hw
    have : (1 : ℤ) < 2 ^ (X.w - 1) := by
      have : (2 : ℤ) ≤ 2 ^ (X.w - 1) := by
        calc (2 : ℤ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (X.w - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    split_ifs
    · simp; linarith
    · simp
  by_cases haD : a ∈ D
  · have hneg : Y2.v 62 < 0 := by rw [e62, if_pos haD]; norm_num
    have hzok : zok X.w t1bHS Z := ⟨hr33, by rw [if_neg hpos]; exact ⟨hz1, h62r, by
      rw [if_pos hneg]; trivial⟩⟩
    refine ZRuns.mono (zsl_runs (E := E) t1bHS Z hzok (P := fun Z' => Z' = zsl t1bHS Z) rfl)
      t1bHS_cost ?_
    rintro Z' rfl
    rw [zsl_t1b_pos Z hpos, ← hY2, if_pos hneg]
    have hD : D ∪ {a} = D := by
      ext v; simp only [Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro (h | rfl); exacts [h, haD]
      · exact Or.inl
    rw [hD] at hsucc
    refine dinv_of X Rl runs dr j i u hi Z Y2 hC (fun y hy _ => efr y hy)
      (fun t _ => by rw [ea]) (fun q _ => by rw [ee]) ?_ ?_
    · rw [hsucc, ee]; exact hMk
    · rw [hsucc]; exact discList_fr D hDL (efr vND (by decide)) (fun t => by rw [ea])
  · have hnn : ¬ Y2.v 62 < 0 := by rw [e62, if_neg haD]; norm_num
    have hz2 : zok X.w vB2 Y2 := by
      apply vB2_zok
      · rw [e61']; positivity
      · rw [e61']; exact hcB
      · rw [efr 27 (by decide)]; exact hnd0
      · rw [efr 27 (by decide)]; exact hnd1
      · rw [efr 27 (by decide)]; exact hndW
    have hzok : zok X.w t1bHS Z := ⟨hr33, by rw [if_neg hpos]; exact ⟨hz1, h62r, by
      rw [if_neg hnn]; exact hz2⟩⟩
    refine ZRuns.mono (zsl_runs (E := E) t1bHS Z hzok (P := fun Z' => Z' = zsl t1bHS Z) rfl)
      t1bHS_cost ?_
    rintro Z' rfl
    rw [zsl_t1b_pos Z hpos, ← hY2, if_neg hnn]
    obtain ⟨f1, f2, f3, f4, f5⟩ := vB2_eff Y2
    rw [e61', Int.toNat_natCast, ee] at f1
    refine dinv_of X Rl runs dr j i u hi Z (zsl vB2 Y2) hC
      (fun y hy h27 => by rw [f5 y hy h27, efr y hy]) (fun t ht => by rw [f3 t ht, ea])
      (fun q hq => by rw [f1, Function.update_of_ne (hq m)]) ?_ ?_
    · rw [hsucc, f1]; exact marks_add X g D Z.e a haM hMk haD
    · rw [hsucc]
      refine discList_add D Z _ a haD hDL (by rw [f4, efr 27 (by decide)]) (fun t => ?_)
      rw [f2 t, efr 27 (by decide), e60, ea]

theorem main (S : QSt) (hS : S.OK) (X : QCtx) (hXS : X.S = S) (E : Env) (Rl : List ℤ)
    (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ) (hst : X.st = .ok Rl runs dr)
    (j : Fin X.JJ) (i : ℕ) (hi : i < X.cs.length) (u : ℕ) (hu : u < X.KK * X.LL) (Z : ZS)
    (hC : CInv X Rl runs dr j i u Z) :
    ZRuns E X.w t1bHS Z 200 (fun Z' => DInv X Rl runs dr j i (u + 1) Z' ∧ Z'.v vU = u ∧
        Z'.v vONE3 = 1) := by
  have hL : 0 < X.LL := by
    rcases Nat.eq_zero_or_pos X.LL with h | h
    · rw [h] at hu; simp at hu
    · exact h
  let k : Fin X.KK := ⟨u / X.LL, (Nat.div_lt_iff_lt_mul hL).mpr hu⟩
  let i' : Fin X.LL := ⟨u % X.LL, Nat.mod_lt _ hL⟩
  have hku : (k : ℕ) * X.LL + i' = u := Nat.div_add_mod' u X.LL
  have hans := hC.2.2.2.2.2.2.2.2 k i' hku
  have hS' : X.S.OK := hXS ▸ hS
  cases hopt : RecoveryStorage3SUM.Variant.invOf X.cfg X.as.length X.bs.toFinset Rl.toFinset runs dr
      j k i' (residue (runs j).1 (X.cs.getD i 0)) with
  | none =>
    rw [hopt] at hans
    exact case_none X E Rl runs dr (big_bound X hS').2 j i hi u Z hC k i' hku hopt hans
  | some x =>
    rw [hopt] at hans
    exact case_some S hS X hXS E Rl runs dr hst j i hi u hu Z hC k i' hku x hopt hans

end RS3_QT_t1b

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.QR in
theorem solution (S : QSt) (hS : S.OK) : ∃ ph : HS, ph.CoinFree ∧ ph.EvalFree ∧ ∃ k₀ : ℕ,
    ∀ X : QCtx, X.S = S → ∀ (E : Env) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
      (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ), X.st = .ok Rl runs dr →
      ∀ (j : Fin X.JJ) (i : ℕ), i < X.cs.length → ∀ u < X.KK * X.LL, ∀ Z : ZS,
      CInv X Rl runs dr j i u Z →
      ZRuns E X.w ph Z k₀ (fun Z' => DInv X Rl runs dr j i (u + 1) Z' ∧ Z'.v vU = u ∧
        Z'.v vONE3 = 1) :=
  ⟨RS3_QT_t1b.t1bHS, RS3_QT_t1b.t1bHS_free.1, RS3_QT_t1b.t1bHS_free.2, 200,
    fun X hXS E Rl runs dr hst j i hi u hu Z hC =>
      RS3_QT_t1b.main S hS X hXS E Rl runs dr hst j i hi u hu Z hC⟩
