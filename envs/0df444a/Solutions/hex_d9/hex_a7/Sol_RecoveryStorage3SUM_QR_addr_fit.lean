-- Prove2me | solution 1 for RecoveryStorage3SUM.QR.addr_fit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:59:14.685505+00:00
-- url     : https://prove2.me/submissions/7cc70e1d-ce3c-419b-b6af-f3d124a6fd61

import Mathlib
import Definitions.hex_97.hex_e5.Def_RecoveryStorage3SUM_QR2

set_option autoImplicit false

namespace RS3_QR5W

open RecoveryStorage3SUM.FN RecoveryStorage3SUM.Variant

theorem len_flatMap_le {α β : Type} (l : List α) (f : α → List β) (B : ℕ)
    (h : ∀ x ∈ l, (f x).length ≤ B) : (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    nlinarith

theorem primeAbove_le (N : ℕ) (hN : N ≠ 0) : primeAbove N ≤ 2 * N := by
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul N hN
  exact le_trans (Nat.find_min' (Nat.exists_infinite_primes N) ⟨h1.le, hp⟩) h2

theorem lam_le (D N : ℕ) : lam D N ≤ D * (N + 2) := by
  unfold lam
  have := Nat.log_lt_self 2 (x := N + 2) (by omega)
  exact Nat.mul_le_mul_left D (by omega)

theorem storedList_len (N T D : ℕ) (f : ℕ → ℕ) (dr : ℕ → ℕ) :
    (storedList N T D f dr).length ≤
      6 + N + 4 * (8 * (params N T D f).P * (params N T D f).l + (params N T D f).P ^ 2) := by
  unfold storedList
  simp only []
  split_ifs with hr
  · simp only [List.length_append, List.length_cons, List.length_nil]
    obtain ⟨h1, h2, h3⟩ := hr
    have hA := len_flatMap_le (List.range (params N T D f).ell)
      (fun i => (List.finRange (params N T D f).t).flatMap fun j =>
        [((hashes (params N T D f) dr i j).1 : ℤ), ((hashes (params N T D f) dr i j).2 : ℤ)])
      ((params N T D f).t * 2) (fun i _ => by
        refine le_trans (len_flatMap_le _ _ 2 (fun j _ => by simp)) ?_
        simp)
    have hB := len_flatMap_le (List.range (params N T D f).ell)
      (fun i => (tablePairs N f (params N T D f) dr i).flatMap fun x => [x.1, x.2])
      ((params N T D f).m * 2) (fun i _ => by
        refine le_trans (len_flatMap_le _ _ 2 (fun j _ => by simp)) ?_
        simp [tablePairs])
    simp only [List.length_range] at hA hB
    -- parameter facts
    have hm : 1 ≤ (params N T D f).m := by
      show 1 ≤ (params N T D f).M0 / (params N T D f).t
      exact Nat.div_pos h3 h2
    have hmt : (params N T D f).m * (params N T D f).t ≤ (params N T D f).M0 := by
      show (params N T D f).M0 / (params N T D f).t * (params N T D f).t ≤ _
      exact Nat.div_mul_le_self _ _
    have hM0 : (params N T D f).M0 ≤ (params N T D f).P ^ 2 := by
      show prodTarget _ _ ≤ _
      exact Nat.div_le_self _ _
    have hell : (params N T D f).ell * ((params N T D f).m * (params N T D f).t) ≤
        8 * (params N T D f).P * (params N T D f).l + (params N T D f).m * (params N T D f).t := by
      show (8 * (params N T D f).P * (params N T D f).l + (params N T D f).m * (params N T D f).t - 1)
        / ((params N T D f).m * (params N T D f).t) * ((params N T D f).m * (params N T D f).t) ≤ _
      exact le_trans (Nat.div_mul_le_self _ _) (Nat.sub_le _ _)
    have key : ∀ e m t M P l : ℕ, 1 ≤ m → 1 ≤ t → m * t ≤ M → M ≤ P ^ 2 →
        e * (m * t) ≤ 8 * P * l + m * t → e * (t * 2) + e * (m * 2) ≤ 4 * (8 * P * l + P ^ 2) := by
      intro e m t M P l hm ht hmt hM he
      have e1 : e * t ≤ e * (m * t) := Nat.mul_le_mul_left e (Nat.le_mul_of_pos_left t hm)
      have e2 : e * m ≤ e * (m * t) := Nat.mul_le_mul_left e (Nat.le_mul_of_pos_right m ht)
      nlinarith
    have := key _ _ _ _ _ _ hm h2 hmt hM0 hell
    linarith
  · simp
    omega

theorem rootP_le (n u v k : ℕ) (hn : 1 ≤ n) (hv : 0 < v) (huv : u ≤ k * v) :
    rootP n u v ≤ n ^ k := by
  unfold rootP iroot
  have hs : (Nat.findGreatest (fun r => r ^ v ≤ n ^ u) (n ^ u)) ^ v ≤ n ^ u :=
    Nat.findGreatest_spec (P := fun r => r ^ v ≤ n ^ u) (Nat.zero_le _)
      (by simp [Nat.pos_iff_ne_zero.mp hv])
  have h2 : n ^ u ≤ (n ^ k) ^ v := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right hn huv
  exact (Nat.pow_le_pow_iff_left (Nat.pos_iff_ne_zero.mp hv)).mp (le_trans hs h2)

theorem tbl_arith (N D Y P l : ℕ) (hNY : N + 2 ≤ 4 * Y ^ 5) (hD : 1 ≤ D) (hP : P ≤ 2 * N)
    (hl : l ≤ D * (N + 2)) : 6 + N + 4 * (8 * P * l + P ^ 2) ≤ 1312 * D * Y ^ 10 := by
  have h1 : P * l ≤ (2 * N) * (D * (N + 2)) := Nat.mul_le_mul hP hl
  have h2 : P ^ 2 ≤ (2 * N) ^ 2 := Nat.pow_le_pow_left hP 2
  have h3 : (N + 2) ^ 2 ≤ (4 * Y ^ 5) ^ 2 := Nat.pow_le_pow_left hNY 2
  have h4 : (N + 2) ^ 2 ≤ D * (N + 2) ^ 2 := Nat.le_mul_of_pos_left _ hD
  have h5 : D * (N + 2) ^ 2 ≤ D * (4 * Y ^ 5) ^ 2 := Nat.mul_le_mul_left D h3
  nlinarith

theorem arith1 (n lg Y q cJ cK D W J K L a b c : ℕ) (hY : n + 2 < Y) (hlg : lg < Y) (hD : 1 ≤ D)
    (hJ : J = cJ * lg) (hK : K = cK * lg) (hL : L ≤ 6 * Y ^ 3)
    (hW : W ≤ 7 + n + n + J * (1 + K * (L * Y) + K * (L * (1 + 1312 * D * Y ^ 10))))
    (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ q * n) :
    W + 4 + a + b + c + (5 + J * (2 + c * K * L)) ≤
      10000 * ((q + 1) * (cJ + 1) * (cK + 1) * D * Y ^ 15) := by
  have hY1 : 1 ≤ Y := by omega
  have hJ' : J ≤ cJ * Y := hJ ▸ Nat.mul_le_mul_left _ hlg.le
  have hK' : K ≤ cK * Y := hK ▸ Nat.mul_le_mul_left _ hlg.le
  have hKL : K * L ≤ cK * Y * (6 * Y ^ 3) := Nat.mul_le_mul hK' hL
  have hY10 : Y ≤ Y ^ 10 := Nat.le_self_pow (by norm_num) Y
  have hY10' : 1 ≤ Y ^ 10 := Nat.one_le_pow _ _ hY1
  have hDY : Y ^ 10 ≤ D * Y ^ 10 := Nat.le_mul_of_pos_left _ hD
  have hrun : 1 + K * (L * Y) + K * (L * (1 + 1312 * D * Y ^ 10)) ≤
      1 + cK * Y * (6 * Y ^ 3) * (1314 * D * Y ^ 10) := by
    have e : 1 + K * (L * Y) + K * (L * (1 + 1312 * D * Y ^ 10)) =
        1 + K * L * (Y + 1 + 1312 * D * Y ^ 10) := by ring
    have h2 : Y + 1 + 1312 * D * Y ^ 10 ≤ 1314 * D * Y ^ 10 := by linarith
    rw [e]; exact Nat.add_le_add_left (Nat.mul_le_mul hKL h2) 1
  have hJrun := Nat.mul_le_mul hJ' hrun
  have hcY : c ≤ q * Y := le_trans hc (Nat.mul_le_mul_left _ (by omega))
  have hcKL : c * K * L ≤ q * Y * (cK * Y * (6 * Y ^ 3)) := by
    rw [mul_assoc]; exact Nat.mul_le_mul hcY hKL
  have hub : J * (2 + c * K * L) ≤ cJ * Y * (2 + q * Y * (cK * Y * (6 * Y ^ 3))) :=
    Nat.mul_le_mul hJ' (Nat.add_le_add_left hcKL 2)
  have hmono : ∀ x1 x2 x3 x4 e : ℕ, x1 ≤ q + 1 → x2 ≤ cJ + 1 → x3 ≤ cK + 1 → x4 ≤ D → e ≤ 15 →
      x1 * x2 * x3 * x4 * Y ^ e ≤ (q + 1) * (cJ + 1) * (cK + 1) * D * Y ^ 15 := by
    intro x1 x2 x3 x4 e h1 h2 h3 h4 h5
    have := Nat.pow_le_pow_right hY1 h5
    gcongr
  have m1 := hmono 1 1 1 1 0 (by omega) (by omega) (by omega) hD (by omega)
  have m2 := hmono 1 1 1 1 1 (by omega) (by omega) (by omega) hD (by omega)
  have m3 := hmono q 1 1 1 1 (by omega) (by omega) (by omega) hD (by omega)
  have m4 := hmono 1 cJ 1 1 1 (by omega) (by omega) (by omega) hD (by omega)
  have m5 := hmono 1 cJ cK D 15 (by omega) (by omega) (by omega) le_rfl (by omega)
  have m6 := hmono q cJ cK 1 6 (by omega) (by omega) (by omega) hD (by omega)
  have hnY : n ≤ Y := by omega
  nlinarith

theorem arith2 (lgn q cJ cK D bQ bF b kp lH : ℕ) (hlg : 1 ≤ lgn) (hD : 64 * (D + 4) ≤ bQ)
    (hb : 16 * (bQ + bF + kp + lH + Nat.log 2 (q + 1) + cJ + cK + 8) ≤ b) :
    10000 * ((q + 1) * (cJ + 1) * (cK + 1) * D * (2 ^ lgn) ^ 15) * 2 ^ (8 * (bQ + bF) * lgn) <
      2 ^ (b * lgn - 2) := by
  have h2 : q + 1 ≤ 2 ^ (Nat.log 2 (q + 1) + 1) := (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have h3 : cJ + 1 ≤ 2 ^ cJ := Nat.lt_two_pow_self
  have h4 : cK + 1 ≤ 2 ^ cK := Nat.lt_two_pow_self
  have h5 : D ≤ 2 ^ D := Nat.lt_two_pow_self.le
  have hA : (q + 1) * (cJ + 1) * (cK + 1) * D * (2 ^ lgn) ^ 15 * 2 ^ (8 * (bQ + bF) * lgn) ≤
      2 ^ (Nat.log 2 (q + 1) + 1 + cJ + cK + D + lgn * 15 + 8 * (bQ + bF) * lgn) := by
    rw [← pow_mul, pow_add, pow_add, pow_add, pow_add, pow_add]
    gcongr
  have hE : 14 + (Nat.log 2 (q + 1) + 1 + cJ + cK + D + lgn * 15 + 8 * (bQ + bF) * lgn) ≤
      b * lgn - 2 := by
    apply Nat.le_sub_of_add_le
    have hm := Nat.mul_le_mul_right lgn hb
    have e1 : Nat.log 2 (q + 1) ≤ Nat.log 2 (q + 1) * lgn := Nat.le_mul_of_pos_right _ hlg
    have e2 : cJ ≤ cJ * lgn := Nat.le_mul_of_pos_right _ hlg
    have e3 : cK ≤ cK * lgn := Nat.le_mul_of_pos_right _ hlg
    have e4 : bQ ≤ bQ * lgn := Nat.le_mul_of_pos_right _ hlg
    have z1 := Nat.zero_le (kp * lgn)
    have z2 := Nat.zero_le (lH * lgn)
    have z3 := Nat.zero_le (bF * lgn)
    nlinarith
  calc 10000 * ((q + 1) * (cJ + 1) * (cK + 1) * D * (2 ^ lgn) ^ 15) * 2 ^ (8 * (bQ + bF) * lgn)
      = 10000 * ((q + 1) * (cJ + 1) * (cK + 1) * D * (2 ^ lgn) ^ 15 * 2 ^ (8 * (bQ + bF) * lgn)) := by
        ring
    _ ≤ 10000 * 2 ^ (Nat.log 2 (q + 1) + 1 + cJ + cK + D + lgn * 15 + 8 * (bQ + bF) * lgn) :=
        Nat.mul_le_mul_left _ hA
    _ < 2 ^ 14 * 2 ^ (Nat.log 2 (q + 1) + 1 + cJ + cK + D + lgn * 15 + 8 * (bQ + bF) * lgn) :=
        Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ = 2 ^ (14 + (Nat.log 2 (q + 1) + 1 + cJ + cK + D + lgn * 15 + 8 * (bQ + bF) * lgn)) :=
        (pow_add _ _ _).symm
    _ ≤ 2 ^ (b * lgn - 2) := Nat.pow_le_pow_right (by norm_num) hE

end RS3_QR5W

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.QR
  RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN RecoveryStorage3SUM.Variant RS3_QR5W in
theorem solution (S : QSt) (hS : S.OK) : ∀ X : QCtx, X.S = S → ∀ (Rl : List ℤ)
    (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ), X.st = .ok Rl runs dr →
      ((X.gb + X.ub : ℕ) : ℤ) * 2 ^ (8 * (S.G.bQ + S.G.bF) * X.lgn) < 2 ^ (X.w - 2) := by
  intro X hXS Rl runs dr hst
  subst hXS
  obtain ⟨hc, hac, hD, -, hbQ, -, -, hbF, hb⟩ := hS
  have hleg := X.hleg
  have hq := X.hq
  have hwf := X.hwf
  rw [hst] at hwf
  obtain ⟨hn0, hRl, -, -, hruns, -⟩ := hwf
  have hn : X.as.length = X.n := hleg.as_length
  have hn1 : 1 ≤ X.as.length := by omega
  obtain ⟨Y, hYdef⟩ : ∃ Y, Y = 2 ^ X.lgn := ⟨_, rfl⟩
  have hnY : X.n + 2 < Y := by
    rw [hYdef]; exact Nat.lt_pow_succ_log_self (by norm_num) _
  have hlgY : X.lgn < Y := by rw [hYdef]; exact Nat.lt_two_pow_self
  have hlgeq : lg X.as.length = X.lgn := by
    show Nat.log 2 (X.as.length + 2) + 1 = Nat.log 2 (X.n + 2) + 1
    rw [hn]
  have hY1 : 1 ≤ Y := by omega
  -- the parameters
  have hL : X.LL ≤ 6 * Y ^ 3 := by
    show 6 * (max 1 (rootP X.as.length (X.cfg.c - 2 * X.cfg.a) (2 * X.cfg.c)) * lg X.as.length ^ 2)
      ≤ 6 * Y ^ 3
    have r := rootP_le X.as.length (X.cfg.c - 2 * X.cfg.a) (2 * X.cfg.c) 1 hn1
      (by show 0 < 2 * X.S.cfg.c; omega)
      (by show X.S.cfg.c - 2 * X.S.cfg.a ≤ 1 * (2 * X.S.cfg.c); omega)
    have h1 : max 1 (rootP X.as.length (X.cfg.c - 2 * X.cfg.a) (2 * X.cfg.c)) ≤ Y := by
      rw [pow_one] at r; omega
    have h2 : lg X.as.length ^ 2 ≤ Y ^ 2 := by rw [hlgeq]; exact Nat.pow_le_pow_left hlgY.le 2
    have h3 := Nat.mul_le_mul h1 h2
    rw [show Y ^ 3 = Y * Y ^ 2 by ring]; omega
  have hRp : X.Rp ≤ Y ^ 5 := by
    show rootP X.as.length (3 * X.cfg.c + 2 * X.cfg.a) (2 * X.cfg.c) * lg X.as.length ^ 3 ≤ Y ^ 5
    have r := rootP_le X.as.length (3 * X.cfg.c + 2 * X.cfg.a) (2 * X.cfg.c) 2 hn1
      (by show 0 < 2 * X.S.cfg.c; omega)
      (by show 3 * X.S.cfg.c + 2 * X.S.cfg.a ≤ 2 * (2 * X.S.cfg.c); omega)
    have h1 : X.as.length ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : lg X.as.length ^ 3 ≤ Y ^ 3 := by rw [hlgeq]; exact Nat.pow_le_pow_left hlgY.le 3
    have h3 := Nat.mul_le_mul (le_trans r h1) h2
    rw [show Y ^ 5 = Y ^ 2 * Y ^ 3 by ring]; exact h3
  have hp : ∀ j, 2 ≤ (runs j).1 ∧ 2 * (runs j).1 + 2 ≤ 4 * Y ^ 5 := by
    intro j
    have h := hruns j
    simp only [passingAttemptsP, attemptSpaceP, primeSpaceP, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Ico] at h
    obtain ⟨⟨⟨⟨-, h2⟩, hpr⟩, -⟩, -⟩ := h
    have := hpr.two_le
    constructor
    · exact this
    · have : (runs j).1 + 1 ≤ 2 * X.Rp := h2
      omega
  have hTB : ∀ j (f : ℕ → ℕ) (d : ℕ → ℕ),
      (storedList (2 * (runs j).1) (X.cfg.T X.as.length) X.cfg.D f d).length ≤
        1312 * X.cfg.D * Y ^ 10 := by
    intro j f d
    refine le_trans (storedList_len _ _ _ _ _) (tbl_arith _ _ Y _ _ (hp j).2 hD ?_ ?_)
    · exact primeAbove_le _ (by have := (hp j).1; omega)
    · exact lam_le _ _
  have hpart : ∀ j k i, (part ((runs j).2 k) i).card ≤ X.n := by
    intro j k i
    unfold part
    refine le_trans Finset.card_image_le (le_trans (Finset.card_filter_le _ _) ?_)
    rw [Finset.card_attach, ← hn]; exact List.toFinset_card_le _
  -- the stored length
  have hW : X.W ≤ 7 + X.n + X.n + X.JJ * (1 + X.KK * (X.LL * Y) +
      X.KK * (X.LL * (1 + 1312 * X.cfg.D * Y ^ 10))) := by
    have hWeq : X.W = (storedWords X.cfg X.as X.bs (.ok Rl runs dr)).length := by
      unfold QCtx.W QCtx.ws; rw [hst]
    rw [hWeq]
    simp only [RecoveryStorage3SUM.Variant.storedWords, List.length_append, List.length_cons, List.length_nil,
      Finset.length_sort]
    have h1 : X.bs.toFinset.card ≤ X.n := hleg.bs_length ▸ List.toFinset_card_le _
    have h2 : Rl.length ≤ X.n := by
      rw [hRl, ← hn]; exact min_le_right _ _
    have h3 : ((List.finRange X.JJ).flatMap fun j =>
        [((runs j).1 : ℤ)] ++
          ((List.finRange X.KK).flatMap fun k => (List.finRange X.LL).flatMap fun i =>
            ((part ((runs j).2 k) i).card : ℤ) :: (part ((runs j).2 k) i).sort (· ≤ ·)) ++
          ((List.finRange X.KK).flatMap fun k => (List.finRange X.LL).flatMap fun i =>
            ((storedList (2 * (runs j).1) (X.cfg.T X.as.length) X.cfg.D
              (gMap X.bs.toFinset Rl.toFinset (runs j) k i) (dr (j, k, i))).length : ℤ) ::
              storedList (2 * (runs j).1) (X.cfg.T X.as.length) X.cfg.D
              (gMap X.bs.toFinset Rl.toFinset (runs j) k i) (dr (j, k, i)))).length ≤ X.JJ * (1 + X.KK * (X.LL * Y) +
              X.KK * (X.LL * (1 + 1312 * X.cfg.D * Y ^ 10))) := by
      refine le_trans (len_flatMap_le _ _ (1 + X.KK * (X.LL * Y) +
        X.KK * (X.LL * (1 + 1312 * X.cfg.D * Y ^ 10))) fun j _ => ?_) (by simp)
      simp only [List.length_append, List.length_singleton]
      refine Nat.add_le_add (Nat.add_le_add_left ?_ 1) ?_
      · refine le_trans (len_flatMap_le _ _ (X.LL * Y) fun k _ => ?_) (by simp)
        refine le_trans (len_flatMap_le _ _ Y fun i _ => ?_) (by simp)
        simp only [List.length_cons, Finset.length_sort]
        have := hpart j k i
        omega
      · refine le_trans (len_flatMap_le _ _ (X.LL * (1 + 1312 * X.cfg.D * Y ^ 10)) fun k _ => ?_)
          (by simp)
        refine le_trans (len_flatMap_le _ _ (1 + 1312 * X.cfg.D * Y ^ 10) fun i _ => ?_) (by simp)
        simp only [List.length_cons]
        have := hTB j (gMap X.bs.toFinset Rl.toFinset (runs j) k i) (dr (j, k, i))
        omega
    omega
  -- assemble
  have ha : X.as'.length ≤ X.n := hn ▸ (List.subperm_of_subset hq.as'_nodup hq.as'_subset).length_le
  have hb' : X.bs'.length ≤ X.n :=
    hleg.bs_length ▸ (List.subperm_of_subset hq.bs'_nodup hq.bs'_subset).length_le
  have hJ : X.JJ = X.cfg.cJ * X.lgn := by show X.cfg.cJ * lg X.as.length = _; rw [hlgeq]
  have hK : X.KK = X.cfg.cK * X.lgn := by show X.cfg.cK * lg X.as.length = _; rw [hlgeq]
  have h1 := arith1 X.n X.lgn Y X.S.q X.cfg.cJ X.cfg.cK X.cfg.D X.W X.JJ X.KK X.LL X.as'.length
    X.bs'.length X.cs.length hnY hlgY hD hJ hK hL hW ha hb' hq.cs_length
  have hlg1 : 1 ≤ X.lgn := Nat.succ_pos _
  have h2 := arith2 X.lgn X.S.q X.cfg.cJ X.cfg.cK X.cfg.D X.S.G.bQ X.S.G.bF X.S.b X.S.kp
    (Nat.log 2 X.S.H) hlg1 (by unfold bFit at hbQ; exact hbQ) (by unfold b0 at hb; exact hb)
  rw [← hYdef] at h2
  have h3 : (X.gb + X.ub) * 2 ^ (8 * (X.S.G.bQ + X.S.G.bF) * X.lgn) < 2 ^ (X.w - 2) := by
    have e : X.gb + X.ub = X.W + 4 + X.as'.length + X.bs'.length + X.cs.length +
        (5 + X.JJ * (2 + X.cs.length * X.KK * X.LL)) := rfl
    rw [e]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ h1) h2
  exact_mod_cast h3
