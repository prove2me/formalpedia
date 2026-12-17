-- Prove2me | solution 1 for TeleDriving.AmpleFleet.appC3_pi_strictAnti
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T17:49:18.397235+00:00
-- url     : https://prove2.me/submissions/43d0b2be-3ff9-4cd0-8336-23585e42b0f3

import Mathlib
import Definitions.hex_0a.hex_9a.Def_TeleDriving_ScarceFleet_Model
set_option autoImplicit false
namespace TeleDriving.AmpleFleet

theorem key_sum (w : ℕ → ℝ) (r : ℝ) (h0 : w 0 = 1) (n : ℕ)
    (hw : ∀ k, 1 ≤ k → k ≤ n → r * w (k - 1) ≤ w k) :
    (1 + ∑ i ∈ Finset.Icc 1 n, w i) * (r - 1) ≤ w n * r - 1 := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have ih' := ih (fun k h1 h2 => hw k h1 (by omega))
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h := hw (n+1) (by omega) le_rfl
    simp only [Nat.add_sub_cancel] at h
    nlinarith

theorem weight_succ (mu : ℕ → ℝ → ℝ) (lam : ℝ) (m i : ℕ) :
    TeleDriving.ScarceFleet.weight mu lam m (i+1) =
      TeleDriving.ScarceFleet.weight mu lam m i * TeleDriving.ScarceFleet.rho mu lam m ((i+1 : ℕ) : ℝ) := by
  unfold TeleDriving.ScarceFleet.weight
  rw [Finset.prod_Icc_succ_top (by omega)]

theorem main (mu : ℕ → ℝ → ℝ) (s lam : ℝ) (mbar m : ℕ) (hA1 : TeleDriving.ScarceFleet.Assumption1 mu s)
    (hA2 : TeleDriving.ScarceFleet.Assumption2 mu mbar) (hsize : TeleDriving.ScarceFleet.StandingSize mu s mbar m lam)
    (hreg : TeleDriving.ScarceFleet.IsSupplyRich mu lam m) (q3 : ℝ)
    (hq3 : q3 ∈ Set.Icc (1 : ℝ) m ∧ TeleDriving.ScarceFleet.rho mu lam m q3 = 1 ∧
      ∀ q ∈ Set.Icc (1 : ℝ) m, (TeleDriving.ScarceFleet.rho mu lam m q < 1 ↔ q3 < q)) :
    StrictAntiOn (fun n : ℕ => TeleDriving.ScarceFleet.piMN mu lam m n n) (Set.Icc 1 m) := by
  obtain ⟨hs, hpos, -⟩ := hA1
  obtain ⟨hmb, hlam, -⟩ := hsize
  have hlam0 : 0 < lam := lt_trans (by positivity) hlam
  obtain ⟨qhat, hqh, hmono, hanti⟩ := hA2.2 m hmb
  obtain ⟨hq3m, hrho3, hiff⟩ := hq3
  have hm1 : (1:ℝ) ≤ m := hq3m.1.trans hq3m.2
  have hmem : ((m:ℕ):ℝ) ∈ Set.Icc (1:ℝ) m := ⟨hm1, le_rfl⟩
  -- rho m < 1
  have hmpos := hpos m _ hmem
  have hrm : TeleDriving.ScarceFleet.rho mu lam m (m:ℝ) < 1 := by
    unfold TeleDriving.ScarceFleet.rho
    rw [div_lt_one (by positivity)]; exact hreg
  have hq3lt : q3 < m := (hiff _ hmem).1 hrm
  -- q3 ≤ qhat
  have hq3h : q3 ≤ qhat := by
    by_contra hcon
    push_neg at hcon
    have := hanti ⟨hcon.le, hq3m.2⟩ ⟨hqh.2.le, le_rfl⟩ hq3lt
    simp only at this
    have h3pos := hpos m q3 hq3m
    have h3 : (0:ℝ) < q3 := by linarith [hq3m.1]
    unfold TeleDriving.ScarceFleet.rho at hrho3 hrm
    rw [div_eq_one_iff_eq (by positivity)] at hrho3
    rw [div_lt_one (by positivity)] at hrm
    linarith
  -- weights positive
  have hrpos : ∀ k : ℕ, 1 ≤ k → k ≤ m → 0 < TeleDriving.ScarceFleet.rho mu lam m (k:ℝ) := by
    intro k h1 h2
    have hk : (k:ℝ) ∈ Set.Icc (1:ℝ) m := ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    have := hpos m _ hk
    unfold TeleDriving.ScarceFleet.rho
    have : (0:ℝ) < k := by exact_mod_cast h1
    positivity
  have hWpos : ∀ i : ℕ, i ≤ m → 0 < TeleDriving.ScarceFleet.weight mu lam m i := by
    intro i hi
    unfold TeleDriving.ScarceFleet.weight
    apply Finset.prod_pos
    intro k hk
    rw [Finset.mem_Icc] at hk
    exact hrpos k hk.1 (hk.2.trans hi)
  have hW0 : TeleDriving.ScarceFleet.weight mu lam m 0 = 1 := by
    simp [TeleDriving.ScarceFleet.weight]
  have hDpos : ∀ n : ℕ, n ≤ m → 0 < 1 + ∑ i ∈ Finset.Icc 1 n, TeleDriving.ScarceFleet.weight mu lam m i := by
    intro n hn
    have : 0 ≤ ∑ i ∈ Finset.Icc 1 n, TeleDriving.ScarceFleet.weight mu lam m i :=
      Finset.sum_nonneg (fun i hi => (hWpos i ((Finset.mem_Icc.1 hi).2.trans hn)).le)
    linarith
  refine strictAntiOn_of_add_one_lt (Set.ordConnected_Icc) ?_
  intro n _ hn hn1
  simp only [Set.mem_Icc] at hn hn1
  simp only [TeleDriving.ScarceFleet.piMN]
  set W := TeleDriving.ScarceFleet.weight mu lam m with hW
  set rr := TeleDriving.ScarceFleet.rho mu lam m ((n+1:ℕ):ℝ) with hrr
  have hD := hDpos n (by omega)
  have hrp := hrpos (n+1) (by omega) hn1.2
  have hWn := hWpos n (by omega)
  have hsucc : W (n+1) = W n * rr := weight_succ mu lam m n
  have hsum : ∑ i ∈ Finset.Icc 1 (n+1), W i = ∑ i ∈ Finset.Icc 1 n, W i + W (n+1) :=
    Finset.sum_Icc_succ_top (by omega) _
  have hWn1 : 0 < W (n+1) := hWpos _ hn1.2
  rw [hsum, div_lt_div_iff₀ (by linarith) hD]
  -- goal: W (n+1) * D < W n * (D + W (n+1))
  set D := 1 + ∑ i ∈ Finset.Icc 1 n, W i with hDdef
  have hsum' : 1 + (∑ i ∈ Finset.Icc 1 n, W i + W (n+1)) = D + W (n+1) := by rw [hDdef]; ring
  rw [hsum']
  rcases lt_or_ge rr 1 with h | h
  · rw [hsucc]
    nlinarith [mul_pos hWn hD, mul_pos hWn hWn, mul_pos (mul_pos hWn hWn) hrp]
  · -- rr ≥ 1
    have hlt : ¬ (q3 < ((n+1:ℕ):ℝ)) := by
      intro hc
      have hk : ((n+1:ℕ):ℝ) ∈ Set.Icc (1:ℝ) m := ⟨by exact_mod_cast (by omega : 1 ≤ n+1), by exact_mod_cast hn1.2⟩
      have := (hiff _ hk).2 hc
      linarith
    push_neg at hlt
    have hkey := key_sum W rr hW0 n (by
      intro k hk1 hk2
      have hk : (k:ℝ) ∈ Set.Icc (1:ℝ) m := ⟨by exact_mod_cast hk1, by exact_mod_cast (hk2.trans (by omega))⟩
      have hkn : (k:ℝ) < ((n+1:ℕ):ℝ) := by exact_mod_cast (by omega : k < n+1)
      have hk' : ((n+1:ℕ):ℝ) ∈ Set.Icc (1:ℝ) m := ⟨by exact_mod_cast (by omega : 1 ≤ n+1), by exact_mod_cast hn1.2⟩
      have hmn := hmono ⟨hk.1, (hkn.le.trans hlt).trans hq3h⟩ ⟨hk'.1, hlt.trans hq3h⟩ hkn
      simp only at hmn
      have hpk := hpos m _ hk
      have hpk' := hpos m _ hk'
      have hrk : rr < TeleDriving.ScarceFleet.rho mu lam m (k:ℝ) := by
        rw [hrr]; unfold TeleDriving.ScarceFleet.rho
        have : (0:ℝ) < k := by exact_mod_cast hk1
        apply div_lt_div_of_pos_left hlam0 (by positivity) hmn
      have hk0 : W k = W (k-1) * TeleDriving.ScarceFleet.rho mu lam m (k:ℝ) := by
        have := weight_succ mu lam m (k-1)
        rw [Nat.sub_add_cancel hk1] at this
        exact this
      rw [hk0]
      have := hWpos (k-1) (by omega)
      nlinarith)
    rw [hsucc]
    rw [hsucc] at hWn1
    nlinarith [mul_pos hWn hWn, mul_pos hWn hD]

end TeleDriving.AmpleFleet

theorem solution (mu : ℕ → ℝ → ℝ) (s lam : ℝ) (mbar m : ℕ) (hA1 : TeleDriving.ScarceFleet.Assumption1 mu s)
    (hA2 : TeleDriving.ScarceFleet.Assumption2 mu mbar) (hsize : TeleDriving.ScarceFleet.StandingSize mu s mbar m lam)
    (hreg : TeleDriving.ScarceFleet.IsSupplyRich mu lam m) (q3 : ℝ)
    (hq3 : q3 ∈ Set.Icc (1 : ℝ) m ∧ TeleDriving.ScarceFleet.rho mu lam m q3 = 1 ∧
      ∀ q ∈ Set.Icc (1 : ℝ) m, (TeleDriving.ScarceFleet.rho mu lam m q < 1 ↔ q3 < q)) :
    StrictAntiOn (fun n : ℕ => TeleDriving.ScarceFleet.piMN mu lam m n n) (Set.Icc 1 m) :=
  TeleDriving.AmpleFleet.main mu s lam mbar m hA1 hA2 hsize hreg q3 hq3
