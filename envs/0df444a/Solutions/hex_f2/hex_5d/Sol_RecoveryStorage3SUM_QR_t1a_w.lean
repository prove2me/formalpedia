-- Prove2me | solution 1 for RecoveryStorage3SUM.QR.t1a_w
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:06:21.017178+00:00
-- url     : https://prove2.me/submissions/a6598bd0-a88a-4d27-82b5-89d21a186405

import Mathlib
import Definitions.hex_99.hex_d0.Def_RecoveryStorage3SUM_QT

set_option autoImplicit false

namespace RS3_QT_w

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
    10 + 2 * (cJ + cK + (lq + 1) + (lH + 1)) + l * (kp + 6) + bQ * (8 * l) + 4 ≤ b * l ∧
      16 ≤ b * l := by
  set β := bQ + bF + kp + lH + lq + cJ + cK + 8
  have h1 : kp + 6 ≤ β := by omega
  have h2 : 14 + 2 * (cJ + cK + (lq + 1) + (lH + 1)) ≤ 3 * β := by omega
  have h3 : 16 * β * l ≤ b * l := Nat.mul_le_mul_right _ hb
  have h4 : l * (kp + 6) ≤ β * l := by rw [mul_comm]; exact Nat.mul_le_mul_right _ h1
  have h5 : 3 * β ≤ 3 * β * l := Nat.le_mul_of_pos_right _ hl
  have h6 : bQ * (8 * l) ≤ 8 * β * l := by
    have : bQ ≤ β := by omega
    nlinarith
  refine ⟨by nlinarith, by nlinarith⟩

theorem poly_bound (X : QCtx) (hS : X.S.OK) :
    4 + X.as'.length + X.bs'.length + X.cs.length + X.ub * (4 * X.Mx + 1) +
      32 * (X.JJ * X.KK * X.LL + X.cs.length + X.JJ) + X.JJ + X.KK + X.LL + X.TT + 2 * X.Rp +
      X.n + X.KK * X.LL + 200 < 2 ^ (X.w - 3) ∧ 16 ≤ X.w ∧
      X.ub * 2 ^ (X.S.G.bQ * (8 * X.lgn)) < 2 ^ (X.w - 3) ∧ X.Rp ≤ (2 ^ X.lgn) ^ 5 := by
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
  have hlgn : X.lgn = l := rfl
  rw [hlgn, ← hA]
  refine ⟨lt_of_le_of_lt (hsum.trans hYp) (Nat.pow_lt_pow_right (by norm_num) (by rw [hw]; omega)),
    by rw [hw]; exact hw16, ?_, hRp⟩
  have hub1 : X.ub ≤ X.ub * (4 * X.Mx + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hubE : X.ub ≤ 2 ^ (10 + 2 * γ + l * (X.S.kp + 6)) := by
    have := hsum.trans hYp
    omega
  calc X.ub * 2 ^ (X.S.G.bQ * (8 * l))
      ≤ 2 ^ (10 + 2 * γ + l * (X.S.kp + 6)) * 2 ^ (X.S.G.bQ * (8 * l)) :=
        Nat.mul_le_mul_right _ hubE
    _ = 2 ^ (10 + 2 * γ + l * (X.S.kp + 6) + X.S.G.bQ * (8 * l)) := by rw [← pow_add]
    _ < 2 ^ (X.w - 3) := Nat.pow_lt_pow_right (by norm_num) (by rw [hw]; omega)

/-- The stored words fit: `W < 2^(w-2)`. -/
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

/-- Everything we address or read is `< 2^(w-1)`. -/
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

theorem TT_le (X : QCtx) (hc : 0 < X.cfg.c) (hac : 2 * X.cfg.a ≤ X.cfg.c) (p : ℕ)
    (hp : Nat.Prime p) (hRp : X.Rp ≤ p) : X.TT ≤ p := by
  show max 1 (rootP X.as.length (2 * X.cfg.a) X.cfg.c) ≤ p
  have hp2 := hp.two_le
  set n := X.as.length with hn
  have h1 : rootP n (2 * X.cfg.a) X.cfg.c ≤ max 1 n := by
    have h := iroot_pow_le (n ^ (2 * X.cfg.a)) X.cfg.c hc
    have h2 : n ^ (2 * X.cfg.a) ≤ (max 1 n) ^ X.cfg.c :=
      (Nat.pow_le_pow_left (le_max_right 1 n) _).trans
        (Nat.pow_le_pow_right (by omega) hac)
    exact (Nat.pow_le_pow_iff_left hc.ne').mp (h.trans h2)
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · rw [h0] at h1 ⊢; simp at h1; omega
  · have hmax : max 1 n = n := max_eq_right h0
    rw [hmax] at h1
    have h3 : n ≤ rootP n (3 * X.cfg.c + 2 * X.cfg.a) (2 * X.cfg.c) := by
      unfold rootP iroot
      exact Nat.le_findGreatest (Nat.le_self_pow (by omega) n)
        (Nat.pow_le_pow_right h0 (by omega))
    have h4 : 1 ≤ lg n ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h5 : rootP n (3 * X.cfg.c + 2 * X.cfg.a) (2 * X.cfg.c) ≤ X.Rp := by
      show _ ≤ rootP n (3 * X.cfg.c + 2 * X.cfg.a) (2 * X.cfg.c) * lg n ^ 3
      exact Nat.le_mul_of_pos_right _ h4
    omega

end RS3_QT_w

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FN RS3_RR
  RecoveryStorage3SUM.QR in
theorem solution (S : QSt) (hS : S.OK) (hQL : S.G.Qfn.length ≤ S.G.bQ) (X : QCtx) (hXS : X.S = S)
    (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ) (hst : X.st = .ok Rl runs dr) (j : Fin X.JJ) :
    2 ≤ wgQ S (runs j).1 ∧ 2 * wgQ S (runs j).1 + 2 ≤ X.w ∧
    X.gb + X.ub + X.ub * 2 ^ wgQ S (runs j).1 < 2 ^ (X.w - 1) ∧
    2 * (runs j).1 + 2 ≤ 2 ^ (wgQ S (runs j).1 - 1) ∧ 1 ≤ X.TT ∧ X.TT ≤ (runs j).1 ∧
    Win X.w S.G.Qfn.length ∧ wgQ S (runs j).1 ≤ S.G.bQ * (8 * X.lgn) ∧
    ⌈S.G.CQ * Real.log (((2 * (runs j).1 : ℕ) : ℝ) + 2) ^ S.G.eQ * (X.TT : ℝ)⌉₊ ≤ fnSteps X := by
  subst hXS
  have hS' := hS
  obtain ⟨hc, hac, hD, hGV, hfit, -, -, -, hb⟩ := hS'
  obtain ⟨hprime, hRp, hp2⟩ := RS3_QT_w.p_mem X Rl runs dr hst j
  obtain ⟨hpoly, hw16, hub, hRpA⟩ := RS3_QT_w.poly_bound X hS
  have hW := RS3_QT_w.W_bound X (by omega)
  have hTT := RS3_QT_w.TT_le X hc hac _ hprime hRp
  set p := (runs j).1 with hp
  set k := Nat.log 2 (2 * p + 2) + 1 with hk
  have hwg : wgQ X.S p = X.S.G.bQ * k := rfl
  set l := X.lgn with hl
  have hwl : X.w = X.S.b * l := rfl
  have hl1 : 1 ≤ l := Nat.succ_pos _
  have hbQ : 320 ≤ X.S.G.bQ := by unfold bFit at hfit; omega
  have hb' : 16 * (X.S.G.bQ + 8) ≤ X.S.b := by unfold b0 at hb; omega
  have hlog : k ≤ 8 * l := by
    have e1 : (2 ^ l) ^ 5 = 2 ^ (5 * l) := by rw [← pow_mul, mul_comm]
    have e2 : 2 ^ (5 * l + 3) = 8 * 2 ^ (5 * l) := by rw [pow_add]; ring
    have h1 : 2 * p + 2 < 2 ^ (5 * l + 3) := by
      rw [e2, ← e1]
      have : 1 ≤ (2 ^ l) ^ 5 := Nat.one_le_pow _ _ (by positivity)
      calc 2 * p + 2 < 4 * X.Rp + 1 := by omega
        _ ≤ 4 * (2 ^ l) ^ 5 + 1 := by omega
        _ < 8 * (2 ^ l) ^ 5 := by omega
    have := Nat.log_lt_of_lt_pow (by omega) h1
    omega
  have hwg8 : wgQ X.S p ≤ X.S.G.bQ * (8 * l) := by rw [hwg]; exact Nat.mul_le_mul_left _ hlog
  have hk1 : 1 ≤ k := Nat.succ_pos _
  have hk2 : 2 * k ≤ X.S.G.bQ * k := Nat.mul_le_mul_right _ (by omega)
  have hwb : 16 * (X.S.G.bQ + 8) * l ≤ X.S.b * l := Nat.mul_le_mul_right _ hb'
  have e3 : 16 * (X.S.G.bQ + 8) * l = 2 * (X.S.G.bQ * (8 * l)) + 128 * l := by ring
  have hbw : X.S.b ≤ X.w := by rw [hwl]; exact Nat.le_mul_of_pos_right _ hl1
  refine ⟨by omega, by omega, ?_, ?_, le_max_left _ _, hTT, ?_, hwg8, ?_⟩
  · have hub1 : X.ub ≤ X.ub * (4 * X.Mx + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have hpw : X.ub * 2 ^ wgQ X.S p ≤ X.ub * 2 ^ (X.S.G.bQ * (8 * l)) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hwg8)
    have e1 : 2 ^ (X.w - 2) = 2 ^ (X.w - 3) * 2 := by rw [← pow_succ]; congr 1; omega
    have e2 : 2 ^ (X.w - 1) = 2 ^ (X.w - 2) * 2 := by rw [← pow_succ]; congr 1; omega
    unfold QCtx.gb
    omega
  · have h1 : 2 * p + 2 < 2 ^ k := Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 : 2 ^ k ≤ 2 ^ (wgQ X.S p - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · unfold Win
    have h1 : X.S.G.bQ < 2 ^ X.S.G.bQ := Nat.lt_two_pow_self
    have h2 : 2 ^ (X.S.G.bQ + 8) ≤ 2 ^ (X.w - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (X.S.G.bQ + 8) = 256 * 2 ^ X.S.G.bQ := by rw [pow_add]; ring
    omega
  · unfold fnSteps
    apply Nat.ceil_mono
    have hCQ : 0 < X.S.G.CQ := hGV.1
    have hA : (1 : ℝ) ≤ ((2 * p : ℕ) : ℝ) + 2 := by
      have : (0 : ℝ) ≤ ((2 * p : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hAB : ((2 * p : ℕ) : ℝ) + 2 ≤ 4 * (X.Rp : ℝ) + 2 := by
      have h : ((2 * p : ℕ) : ℝ) ≤ ((4 * X.Rp : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * p ≤ 4 * X.Rp)
      push_cast at h ⊢
      linarith
    have hl0 : 0 ≤ Real.log (((2 * p : ℕ) : ℝ) + 2) := Real.log_nonneg hA
    have hll := Real.log_le_log (by linarith) hAB
    have hpow := pow_le_pow_left₀ hl0 hll X.S.G.eQ
    have hT : (0 : ℝ) ≤ X.TT := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hCQ.le) hT
