-- Prove2me | solution 1 for ElliottHalberstam.ehLevelTheta_of_ehLevel
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:23:10.381745+00:00
-- url     : https://prove2.me/submissions/b83b40a1-d183-42ec-9ce3-e92c89c29dd1

import Mathlib
import Definitions.hex_d8.hex_18.Def_EH_PartialSummation
import Theorems.hex_72.hex_ce.Thm_ElliottHalberstam_ETheta_le_E
import Theorems.hex_c5.hex_9b.Thm_ElliottHalberstam_card_class_le
import Theorems.hex_f4.hex_d9.Thm_ElliottHalberstam_sum_trivial_le
import Theorems.hex_85.hex_1f.Thm_ElliottHalberstam_exists_div_log_rpow_le
import Theorems.hex_df.hex_51.Thm_ElliottHalberstam_transfer

section
open Finset Real ArithmeticFunction

namespace ElliottHalberstam

theorem E_nonneg (x q : ℕ) : 0 ≤ E x q :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

end ElliottHalberstam
end

section
open Finset Real ArithmeticFunction

namespace ElliottHalberstam

theorem sum_Ico_two_sub (g : ℕ → ℝ) {N : ℕ} (hN : 2 ≤ N) :
    ∑ n ∈ Ico 2 N, (g n - g (n + 1)) = g 2 - g N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih => rw [sum_Ico_succ_top hN, ih]; ring

theorem primeCountingMod_eq (N q : ℕ) (a : ZMod q) :
    primeCountingMod N q a = #{m ∈ Ioc 0 N | ((m : ℕ) : ZMod q) = a ∧ m.Prime} := by
  rw [primeCountingMod]
  congr 1
  ext m
  simp only [mem_filter, Nat.mem_primesLE, mem_Ioc]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h2.pos, h1⟩, h3, h2⟩, fun ⟨⟨_, h1⟩, h3, h2⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩

theorem primeCounting_eq (N : ℕ) : Nat.primeCounting N = #{m ∈ Ioc 0 N | m.Prime} := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  congr 1
  ext m
  simp only [mem_filter, Nat.mem_primesLE, mem_Ioc]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h2.pos, h1⟩, h2⟩, fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩⟩

theorem log_natCast_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Real.log n :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < n))

theorem log_weight_nonneg {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log n := by
  rw [sub_nonneg]
  exact Real.log_le_log (by positivity) (by push_cast; linarith)

end ElliottHalberstam
end

section
open Finset Real ArithmeticFunction

namespace ElliottHalberstam

theorem card_class_le_real (n : ℕ) {q : ℕ} (a : ZMod q) :
    (#{m ∈ Ioc 0 n | ((m : ℕ) : ZMod q) = a} : ℝ) ≤ (n : ℝ) / q + 1 := by
  have h : (#{m ∈ Ioc 0 n | ((m : ℕ) : ZMod q) = a} : ℝ) ≤ ((n / q : ℕ) : ℝ) + 1 := by
    exact_mod_cast card_class_le n a
  exact h.trans (by gcongr; exact Nat.cast_div_le)

theorem E_le_trivial (n : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    E n q ≤ 1 * ((n : ℝ) / q + 1) + 2 * n * ((q.totient : ℝ))⁻¹ := by
  have : NeZero q := ⟨by omega⟩
  refine ciSup_le fun u ↦ ?_
  have h1 : (primeCountingMod n q u : ℝ) ≤ (n : ℝ) / q + 1 := by
    refine le_trans ?_ (card_class_le_real n (u : ZMod q))
    rw [primeCountingMod_eq]
    refine Nat.cast_le.2 (card_le_card fun p hp ↦ ?_)
    rw [mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1⟩
  have h2 : (Nat.primeCounting n : ℝ) ≤ n := by
    rw [primeCounting_eq]
    have : #{m ∈ Ioc 0 n | m.Prime} ≤ n := by simpa using card_filter_le (Ioc 0 n) Nat.Prime
    exact_mod_cast this
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hinv : 0 ≤ ((q.totient : ℝ))⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have h3 : 0 ≤ (Nat.primeCounting n : ℝ) / (q.totient : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  calc |(primeCountingMod n q u : ℝ) - (Nat.primeCounting n : ℝ) / (q.totient : ℝ)|
      ≤ |(primeCountingMod n q u : ℝ)| + |(Nat.primeCounting n : ℝ) / (q.totient : ℝ)| :=
        abs_sub _ _
    _ = (primeCountingMod n q u : ℝ) + (Nat.primeCounting n : ℝ) * ((q.totient : ℝ))⁻¹ := by
        rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg h3, div_eq_mul_inv]
    _ ≤ 1 * ((n : ℝ) / q + 1) + 2 * n * ((q.totient : ℝ))⁻¹ := by
        rw [one_mul]
        refine add_le_add h1 (mul_le_mul_of_nonneg_right ?_ hinv)
        linarith

/-- `E_ϑ(x; q)` depends only on `⌊x⌋`. -/
theorem ETheta_floor (x : ℝ) (q : ℕ) : ETheta x q = ETheta (⌊x⌋₊ : ℝ) q := by
  simp only [ETheta, thetaMod, Nat.floor_natCast, ← Chebyshev.theta_eq_theta_coe_floor]

end ElliottHalberstam
end

open Finset Real ArithmeticFunction
open ElliottHalberstam
theorem solution {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') (hθ'1 : θ' ≤ 1)
    (h : EHLevel θ') : EHLevelTheta θ := by
  intro A hA
  have htot : ∀ N : ℕ, 2 ≤ N → Real.log N +
      ∑ n ∈ Ico 2 N, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log n) ≤ 2 * (2 + Real.log N) := by
    intro N hN
    have h1 := sum_Ico_two_sub (fun n : ℕ ↦ -Real.log (n : ℝ)) hN
    beta_reduce at h1
    have h2 : ∑ n ∈ Ico 2 N, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log n) =
        ∑ n ∈ Ico 2 N, (-Real.log n - -Real.log ((n + 1 : ℕ) : ℝ)) :=
      sum_congr rfl fun _ _ ↦ by ring
    rw [h2, h1, Nat.cast_ofNat]
    have := log_natCast_pos hN
    have := Real.log_two_gt_d9
    linarith
  have htriv : ∀ n N Q : ℕ, 2 ≤ n → n ≤ N → Q ≤ N + 1 →
      ∑ q ∈ Icc 1 Q, E n q ≤ 5 * (2 + Real.log N) ^ 3 * (n + Q) := by
    intro n N Q hn hnN hQ
    refine (sum_le_sum fun q hq ↦ E_le_trivial n (mem_Icc.1 hq).1).trans ?_
    refine sum_trivial_le (by omega) hQ zero_le_one ?_
    have : 0 ≤ Real.log N := Real.log_natCast_nonneg N
    linarith
  obtain ⟨C, hC, hb⟩ := transfer (E₁ := fun n q ↦ E n q) (E₂ := fun N q ↦ ETheta N q)
    (α := fun N ↦ Real.log N)
    (w := fun n ↦ Real.log ((n + 1 : ℕ) : ℝ) - Real.log n)
    hθ hθθ' hθ'1 (fun n q ↦ E_nonneg n q)
    (fun N hN ↦ (log_natCast_pos hN).le)
    (fun n hn ↦ log_weight_nonneg hn) htot (fun N q hN hq ↦ ETheta_le_E hN hq)
    htriv h hA
  obtain ⟨K, hK, hm⟩ := exists_div_log_rpow_le hA
  refine ⟨C * K, by positivity, fun x hx ↦ ?_⟩
  have hx0 : (0 : ℝ) ≤ x := by linarith
  set N : ℕ := ⌊x⌋₊ with hNdef
  have hN : 2 ≤ N := Nat.le_floor (by exact_mod_cast hx.le)
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0
  have hxN : x ≤ (N : ℝ) + 1 := (Nat.lt_floor_add_one x).le
  have hQ : ((⌊x ^ θ⌋₊ : ℕ) : ℝ) ≤ ((N : ℝ) + 1) ^ θ :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow hx0 hxN hθ.le)
  calc ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, ETheta x q = ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, ETheta N q :=
        sum_congr rfl fun q _ ↦ ETheta_floor x q
    _ ≤ C * N / Real.log N ^ A := hb N ⌊x ^ θ⌋₊ hN hQ
    _ = C * (N / Real.log N ^ A) := by ring
    _ ≤ C * (K * x / Real.log x ^ A) :=
        mul_le_mul_of_nonneg_left (hm N x (by exact_mod_cast hN) hNx) hC.le
    _ = C * K * x / Real.log x ^ A := by ring
