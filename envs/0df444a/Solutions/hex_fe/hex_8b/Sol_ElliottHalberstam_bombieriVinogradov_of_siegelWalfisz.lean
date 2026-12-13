-- Prove2me | solution 1 for ElliottHalberstam.bombieriVinogradov_of_siegelWalfisz
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:37:53.875578+00:00
-- url     : https://prove2.me/submissions/c98adee7-7e82-4a86-a02d-71f66405d484

import Mathlib
import Definitions.hex_d7.hex_b6.Def_EH_LargeModuli
import Definitions.hex_02.hex_0f.Def_EH_Conductor
import Definitions.hex_b5.hex_bc.Def_EH_SiegelWalfisz
import Definitions.hex_d8.hex_18.Def_EH_PartialSummation
import Theorems.hex_f4.hex_1a.Thm_ElliottHalberstam_ehLevelPsi_of_nonpos
import Theorems.hex_f5.hex_d0.Thm_ElliottHalberstam_absorb
import Theorems.hex_9c.hex_33.Thm_ElliottHalberstam_natLog_add_one_le
import Theorems.hex_88.hex_c0.Thm_ElliottHalberstam_sum_inv_totient_le_sq
import Theorems.hex_71.hex_42.Thm_ElliottHalberstam_sum_EPsi_le_master
import Theorems.hex_64.hex_06.Thm_ElliottHalberstam_master_arith

section
open Finset Real ArithmeticFunction

namespace ElliottHalberstam

theorem EPsi_nonneg (x : ℝ) (q : ℕ) : 0 ≤ EPsi x q :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

end ElliottHalberstam
end

section
open Finset ArithmeticFunction

namespace ElliottHalberstam

theorem two_thirds_le_log_two : (2 : ℝ) / 3 ≤ Real.log 2 := by
  have := Real.log_two_gt_d9; linarith

/-- `ψ(V) ≤ V log V`. -/
theorem sum_vonMangoldt_le (V : ℕ) : ∑ e ∈ Ioc 0 V, Λ e ≤ V * Real.log V := by
  calc ∑ e ∈ Ioc 0 V, Λ e ≤ ∑ _e ∈ Ioc 0 V, Real.log V := by
        refine sum_le_sum fun e he ↦ vonMangoldt_le_log.trans ?_
        have he' := mem_Ioc.1 he
        exact Real.log_le_log (by exact_mod_cast he'.1) (by exact_mod_cast he'.2)
    _ = V * Real.log V := by rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.sub_zero]

end ElliottHalberstam
end

open Finset ArithmeticFunction
open ElliottHalberstam
theorem solution (hSW : SiegelWalfiszStatement) :
    BombieriVinogradovStatementPsi := by
  intro θ hθ
  rcases le_or_gt θ 0 with hθ0 | hθ0
  · exact ehLevelPsi_of_nonpos hθ0
  intro A hA
  set η : ℝ := (1 - 2 * θ) / 3 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  have hη1 : η ≤ 1 := by rw [hη]; linarith
  set B : ℝ := A + 6 with hB
  set A' : ℝ := A + 2 * B + 2 with hA'
  have hB0 : 0 < B := by rw [hB]; linarith
  obtain ⟨Csw, hCsw, hsw⟩ := hSW A' (by rw [hA']; linarith)
  obtain ⟨C1, hC1, h1⟩ := absorb 4 (β := θ + η) (A := A) (by rw [hη]; linarith) hA
  obtain ⟨C2, hC2, h2⟩ := absorb 4 (β := 2 * θ + η) (A := A) (by rw [hη]; linarith) hA
  obtain ⟨C3, hC3, h3⟩ := absorb 4 (β := 2 * θ + 2 * η) (A := A) (by rw [hη]; linarith) hA
  obtain ⟨C5, hC5, h5⟩ := absorb 6 (β := 1 - η / 2) (A := A) (by linarith) hA
  obtain ⟨C6, hC6, h6⟩ := absorb 6 (β := θ + 1 / 2) (A := A) (by linarith) hA
  obtain ⟨C7, hC7, h7⟩ := absorb 1 (β := 2 * θ) (A := A) (by linarith) hA
  have hl2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c : ℝ := 1 + ((Real.log 2) ^ B)⁻¹ with hc
  have hc0 : 0 < c := by rw [hc]; positivity
  refine ⟨8 * c ^ 2 * Csw + 384 * C1 + 384 * C2 + 1536 * C3 + 5040 + 12240 * C5 + 7200 * C6 + C7,
    by positivity, fun x hx ↦ ?_⟩
  -- notation
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  set L : ℝ := Real.log x with hLdef
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hx.le
  have hl23 := two_thirds_le_log_two
  have hL : 0 < L := lt_of_lt_of_le hl2pos hL2
  set a : ℝ := x ^ θ with ha
  set b : ℝ := x ^ η with hb
  have ha1 : 1 ≤ a := Real.one_le_rpow hx1 hθ0.le
  have hb1 : 1 ≤ b := Real.one_le_rpow hx1 hη0.le
  have hax : a ≤ x := by
    have := Real.rpow_le_rpow_of_exponent_le hx1 (show θ ≤ 1 by linarith)
    rwa [Real.rpow_one] at this
  have hbx : b ≤ x := by
    have := Real.rpow_le_rpow_of_exponent_le hx1 hη1
    rwa [Real.rpow_one] at this
  set p : ℝ := L ^ B with hp
  have hp0 : 0 < p := Real.rpow_pos_of_pos hL B
  set r : ℝ := √b with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by linarith)
  set s : ℝ := √x with hs
  set N : ℕ := ⌊x⌋₊ with hN
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0.le
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hx.le)
  set Q : ℕ := ⌊a⌋₊ with hQ
  have hQa : (Q : ℝ) ≤ a := Nat.floor_le (by linarith)
  have hQx : (Q : ℝ) ≤ x := hQa.trans hax
  set U : ℕ := ⌈b⌉₊ with hU
  have hbU : b ≤ U := Nat.le_ceil b
  have hU1 : 1 ≤ U := Nat.ceil_pos.2 (by linarith)
  have hU2 : (U : ℝ) ≤ 2 * b := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ b by linarith)).le
    linarith
  set Q₁ : ℕ := ⌈p⌉₊ with hQ₁
  have hpQ₁ : p ≤ Q₁ := Nat.le_ceil p
  have hQ₁1 : 1 ≤ Q₁ := Nat.ceil_pos.2 hp0
  have hQ₁c : (Q₁ : ℝ) ≤ c * p := by
    have h := (Nat.ceil_lt_add_one hp0.le).le
    have h' : 1 ≤ ((Real.log 2) ^ B)⁻¹ * p := by
      rw [hp, inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hl2pos B), one_mul]
      exact Real.rpow_le_rpow hl2pos.le hL2 hB0.le
    rw [hc]; linarith
  -- the Siegel–Walfisz bound for one modulus
  set w : ℝ := Csw * x / L ^ A' with hw
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have hsmall : ∑ d ∈ Icc 2 Q₁, (d : ℝ) * EPsi x d ≤ (Q₁ : ℝ) ^ 2 * w := by
    calc ∑ d ∈ Icc 2 Q₁, (d : ℝ) * EPsi x d ≤ ∑ _d ∈ Icc 2 Q₁, (Q₁ : ℝ) * w := by
          refine sum_le_sum fun d hd ↦ ?_
          have hd' := mem_Icc.1 hd
          exact mul_le_mul (by exact_mod_cast hd'.2) (hsw x hx d (by omega)) (EPsi_nonneg x d)
            (Nat.cast_nonneg _)
      _ = ((Icc 2 Q₁).card : ℝ) * ((Q₁ : ℝ) * w) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (Q₁ : ℝ) * ((Q₁ : ℝ) * w) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [Nat.card_Icc]; exact_mod_cast (by omega : Q₁ + 1 - 2 ≤ Q₁)
      _ = _ := by ring
  have hsmall0 : 0 ≤ ∑ d ∈ Icc 2 Q₁, (d : ℝ) * EPsi x d :=
    sum_nonneg fun d _ ↦ mul_nonneg (Nat.cast_nonneg d) (EPsi_nonneg x d)
  -- logarithms
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlN0 : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have hlN : Real.log (N : ℝ) ≤ L := Real.log_le_log hNpos hNx
  have hlN1 : 2 + Real.log ((N : ℝ) + 1) ≤ 5 * L := by
    have h : Real.log ((N : ℝ) + 1) ≤ Real.log (2 * x) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) hx0.ne'] at h
    have hl2lt := Real.log_two_lt_d9
    linarith
  have hlN10 : 0 ≤ 2 + Real.log ((N : ℝ) + 1) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ (N : ℝ) + 1 by linarith)
    linarith
  have hψ0 : 0 ≤ ∑ e ∈ Ioc 0 U, Λ e := sum_nonneg fun _ _ ↦ vonMangoldt_nonneg
  have hψ : ∑ e ∈ Ioc 0 U, Λ e ≤ 4 * b * L := by
    have hUpos : (0 : ℝ) < U := by exact_mod_cast hU1
    have hlogU : Real.log (U : ℝ) ≤ 2 * L := by
      have h : Real.log (U : ℝ) ≤ Real.log (x * x) :=
        Real.log_le_log hUpos (by nlinarith)
      rw [Real.log_mul hx0.ne' hx0.ne'] at h
      linarith
    calc ∑ e ∈ Ioc 0 U, Λ e ≤ U * Real.log U := sum_vonMangoldt_le U
      _ ≤ (2 * b) * (2 * L) := mul_le_mul hU2 hlogU (Real.log_natCast_nonneg U) (by linarith)
      _ = 4 * b * L := by ring
  have hsU : r ≤ √(U : ℝ) := Real.sqrt_le_sqrt hbU
  have hsN : √(N : ℝ) ≤ s := Real.sqrt_le_sqrt hNx
  -- the explicit inequality
  have hm := sum_EPsi_le_master x Q hQ₁1 hU1 hU1
  have harith := master_arith (L := L) (a := a) (b := b) (p := p) (r := r) (s := s) (x := x)
    (w := w) (c := c) (Sφ := ∑ k ∈ Icc 1 Q, ((k.totient : ℝ))⁻¹)
    (small := ∑ d ∈ Icc 2 Q₁, (d : ℝ) * EPsi x d) (JQ := ((Nat.log 2 Q + 1 : ℕ) : ℝ))
    (JN := ((Nat.log 2 N + 1 : ℕ) : ℝ)) (lN := Real.log (N : ℝ))
    (lN1 := 2 + Real.log ((N : ℝ) + 1)) (ψV := ∑ e ∈ Ioc 0 U, Λ e) (Q := (Q : ℝ))
    (Q₁ := (Q₁ : ℝ)) (U := (U : ℝ)) (N := (N : ℝ)) (sU := √(U : ℝ)) (sN := √(N : ℝ))
    hL.le (by linarith) (by linarith) hp0 hr0 (Real.sqrt_nonneg x) hx0.le hw0 hc0.le
    (sum_nonneg fun _ _ ↦ by positivity) (sum_inv_totient_le_sq hx hQx) hsmall0 hsmall
    (Nat.cast_nonneg _) (natLog_add_one_le hx hQx) (Nat.cast_nonneg _) (natLog_add_one_le hx hNx)
    hlN0 hlN hlN10 hlN1 hψ0 hψ (Nat.cast_nonneg Q) hQa hpQ₁ hQ₁c (Nat.cast_nonneg U) hU2
    (Nat.cast_nonneg N) hNx hsU (Real.sqrt_nonneg _) hsN
  have hmaster : ∑ q ∈ Icc 1 Q, EPsi x q ≤
      8 * c ^ 2 * (L ^ 2 * p ^ 2 * w) + 384 * (L ^ 4 * (a * b)) + 384 * (L ^ 4 * (a ^ 2 * b)) +
      1536 * (L ^ 4 * (a ^ 2 * b ^ 2)) + 5040 * (L ^ 6 * (x / p)) + 12240 * (L ^ 6 * (x / r)) +
      7200 * (L ^ 6 * (a * s)) + L ^ 1 * a ^ 2 := by
    refine hm.trans (le_trans (le_of_eq ?_) harith)
    unfold moduliBlockBound
    rfl
  -- every term is at most a constant times `x / L ^ A`
  have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hL A
  have ha2 : a ^ 2 = x ^ (2 * θ) := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; push_cast; ring
  have hb2 : b ^ 2 = x ^ (2 * η) := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; push_cast; ring
  have m1 : L ^ 4 * (a * b) ≤ C1 * (x / L ^ A) := by
    rw [ha, hb, ← Real.rpow_add hx0]; exact h1 x hx
  have m2 : L ^ 4 * (a ^ 2 * b) ≤ C2 * (x / L ^ A) := by
    rw [ha2, hb, ← Real.rpow_add hx0]; exact h2 x hx
  have m3 : L ^ 4 * (a ^ 2 * b ^ 2) ≤ C3 * (x / L ^ A) := by
    rw [ha2, hb2, ← Real.rpow_add hx0]; exact h3 x hx
  have m5 : L ^ 6 * (x / r) ≤ C5 * (x / L ^ A) := by
    have hr' : r = x ^ (η / 2) := by
      rw [hr, hb, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]; congr 1; ring
    have : x / r = x ^ (1 - η / 2) := by
      rw [hr', Real.rpow_sub hx0, Real.rpow_one]
    rw [this]; exact h5 x hx
  have m6 : L ^ 6 * (a * s) ≤ C6 * (x / L ^ A) := by
    have : a * s = x ^ (θ + 1 / 2) := by
      rw [ha, hs, Real.sqrt_eq_rpow, ← Real.rpow_add hx0]
    rw [this]; exact h6 x hx
  have m7 : L ^ 1 * a ^ 2 ≤ C7 * (x / L ^ A) := by
    rw [ha2]; exact h7 x hx
  have e4 : L ^ 6 * (x / p) = x / L ^ A := by
    have : p = L ^ A * L ^ 6 := by
      rw [hp, hB, Real.rpow_add hL]; congr 1
      exact_mod_cast Real.rpow_natCast L 6
    rw [this]; field_simp
  have e8 : L ^ 2 * p ^ 2 * w = Csw * (x / L ^ A) := by
    have hp2 : p ^ 2 = L ^ (2 * B) := by
      rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul hL.le]; congr 1; push_cast; ring
    have hA'' : L ^ A' = L ^ A * (L ^ 2 * L ^ (2 * B)) := by
      rw [hA', show A + 2 * B + 2 = A + ((2 : ℕ) + 2 * B) by push_cast; ring,
        Real.rpow_add hL, Real.rpow_add hL, Real.rpow_natCast]
    have hLB : 0 < L ^ (2 * B) := Real.rpow_pos_of_pos hL _
    rw [hw, hp2, hA'']; field_simp
  rw [mul_div_assoc]
  have hR0 : 0 ≤ x / L ^ A := by positivity
  rw [e4, e8] at hmaster
  refine hmaster.trans ?_
  linarith [m1, m2, m3, m5, m6, m7]
