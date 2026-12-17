-- Prove2me | solution 1 for RenyiGapFreeGirth.section_8_comparison
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:55:32.070492+00:00
-- url     : https://prove2.me/submissions/fc7e4ce8-4821-476d-a9a6-640ca00c8161

import Mathlib
import Definitions.hex_a7.hex_be.Def_RenyiGapFreeGirth_Filter

open Matrix
open scoped ComplexOrder

open RenyiGapFreeGirth

namespace A4S8

lemma log2_lt : Real.log 2 < 0.7 := by
  have := Real.log_two_lt_d9; linarith

lemma log2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

/-- `2^(n : ℕ)` as a real power. -/
lemma two_pow_nat (n : ℕ) : (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast 2 n).symm

lemma rpow_le_of_le {x y : ℝ} (h : x ≤ y) : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ y :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

lemma part1 (g : ℝ) (hg : 0 < g) : BoutOurs g < BoutSG g := by
  unfold BoutOurs BoutSG rOf ellOf
  have h1 : (⌈2 * g⌉₊ : ℝ) < 2 * g + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2 : (5 / 4) * (6 + g / Real.log 2) ≤ (⌈(5 / 4) * (6 + g / Real.log 2)⌉₊ : ℝ) :=
    Nat.le_ceil _
  set u := g / Real.log 2 with hu
  have hu2 : u * Real.log 2 = g := div_mul_cancel₀ g log2_pos.ne'
  have hupos : 0 < u := div_pos hg log2_pos
  have hl := log2_lt
  have hgu : g < 0.7 * u := by nlinarith
  have : ((15 * ⌈2 * g⌉₊ : ℕ) : ℝ) < ((17 * ⌈(5 / 4) * (6 + u)⌉₊ : ℕ) : ℝ) := by
    push_cast
    nlinarith
  exact_mod_cast this

lemma part4 : (60 : ℝ) < 85 / (2 * Real.log 2) := by
  rw [lt_div_iff₀ (by have := log2_pos; positivity)]
  have := log2_lt
  linarith


lemma aux_EE (E : ℝ) (hE : 2 ≤ E) : E * E / 2 ≤ E * (E - 1) := by nlinarith
lemma aux_EE' (E : ℝ) (hE : 0 ≤ E) : E * (E - 1) ≤ E * E := by nlinarith
lemma aux_X1 (E : ℝ) (hE : 2 ≤ E) : 1 ≤ E * E := by nlinarith
lemma aux_EX (E : ℝ) (hE : 2 ≤ E) : E ≤ E * E := by nlinarith

lemma aux_E16 (E : ℝ) (hE : 16 ≤ E) : 240 ≤ E * (E - 1) := by nlinarith

lemma theta_pos (p0 : ℝ) (hp0 : 0 < p0) : 0 < thetaPar p0 := by
  unfold thetaPar; exact lt_min hp0 (by norm_num)

lemma binOurs_bounds (p0 : ℝ) (hp0 : 0 < p0) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : ℝ, 1 ≤ g →
      g * (2 : ℝ) ^ (60 * g) ≤ (BinOurs g p0 : ℝ) ∧
        (BinOurs g p0 : ℝ) ≤ C * (g * (2 : ℝ) ^ (60 * g)) := by
  have hθ := theta_pos p0 hp0
  set θ := thetaPar p0 with hθdef
  set K1 : ℝ := 65 + 17 / θ with hK1
  have hK1pos : 0 < K1 := by positivity
  set K : ℝ := 1 / 4 + K1 / 16 + 3 / 16 + 1 + 6 + K1 with hK
  have hKpos : 0 < K := by positivity
  refine ⟨36864 * K * 3 * 2 ^ 30, by positivity, ?_⟩
  intro g hg
  have hr1 : 2 * g ≤ (rOf g : ℝ) := Nat.le_ceil _
  have hr2 : (rOf g : ℝ) < 2 * g + 1 := Nat.ceil_lt_add_one (by linarith)
  unfold BinOurs Npar mPar hPar tPar sPar dpar Dpar
  rw [← hθdef]
  generalize rOf g = r at hr1 hr2 ⊢
  have hr1' : 2 ≤ r := by
    have : (2 : ℝ) ≤ r := by linarith
    exact_mod_cast this
  generalize hD : 2 ^ (15 * r) = D
  generalize hs : max (30 * r + 16) ⌈((r : ℝ) + 16) / θ⌉₊ = s
  generalize ht : s + 15 * r + 3 = t
  generalize hh1 : ⌈(((4 * (D * (D - 1)) + t + 3 : ℕ) : ℝ) / 16)⌉₊ = h1
  generalize hh2 : 6 * (D - 1) + t = h2
  generalize hh : max h1 h2 = h
  -- real versions
  have hD1 : 1 ≤ D := by rw [← hD]; exact Nat.one_le_two_pow
  set R : ℝ := (r : ℝ) with hRdef
  set E : ℝ := (D : ℝ) with hEdef
  have hE : E = (2 : ℝ) ^ (15 * r) := by rw [hEdef, ← hD]; push_cast; ring
  have hE2 : 2 ≤ E := by
    rw [hE]
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (15 * r) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hE16 : 16 ≤ E := by
    rw [hE]
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (15 * r) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hE240 : 240 ≤ E * (E - 1) := aux_E16 E hE16
  set X : ℝ := E * E with hXdef
  have hX : X = (2 : ℝ) ^ ((30 * r : ℕ) : ℝ) := by
    rw [hXdef, hE, ← pow_add, two_pow_nat]; congr 1; push_cast; ring
  have hXlo : (2 : ℝ) ^ (60 * g) ≤ X := by
    rw [hX]; apply rpow_le_of_le; push_cast; linarith
  have hXhi : X ≤ 2 ^ 30 * (2 : ℝ) ^ (60 * g) := by
    rw [hX]
    calc (2 : ℝ) ^ ((30 * r : ℕ) : ℝ) ≤ (2 : ℝ) ^ (60 * g + 30) := by
          apply rpow_le_of_le; push_cast; linarith
      _ = 2 ^ 30 * (2 : ℝ) ^ (60 * g) := by
          rw [Real.rpow_add (by norm_num), mul_comm]; norm_num
  have hRE : R ≤ E := by
    have h' : r < D := by
      rw [← hD]
      calc r < 2 ^ r := Nat.lt_two_pow_self
        _ ≤ 2 ^ (15 * r) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : (r : ℝ) < (D : ℝ) := by exact_mod_cast h'
    linarith
  have hX1 : 1 ≤ X := aux_X1 E hE2
  have hEX : E ≤ X := aux_EX E hE2
  have hR1 : 1 ≤ R := by linarith
  -- d
  have hdR : ((D * (D - 1) : ℕ) : ℝ) = E * (E - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub hD1]; push_cast; rfl
  -- s and t
  have hsR : (s : ℝ) ≤ 30 * R + 16 + ((R + 16) / θ + 1) := by
    rw [← hs, Nat.cast_max]
    have hc : (⌈((r : ℝ) + 16) / θ⌉₊ : ℝ) < (R + 16) / θ + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hpos : 0 ≤ (R + 16) / θ := by positivity
    apply max_le
    · push_cast; linarith
    · linarith
  have htR : (t : ℝ) ≤ K1 * R := by
    have h17 : (R + 16) / θ ≤ 17 / θ * R := by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hθ.le; linarith
    have : (t : ℝ) = s + 15 * R + 3 := by rw [← ht]; push_cast; rfl
    rw [this, hK1, add_mul]
    linarith
  have htX : (t : ℝ) ≤ K1 * X := by
    calc (t : ℝ) ≤ K1 * R := htR
      _ ≤ K1 * X := mul_le_mul_of_nonneg_left (by linarith) hK1pos.le
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  -- h1, h2, h
  have hnum : (((4 * (D * (D - 1)) + t + 3 : ℕ) : ℝ)) = 4 * (E * (E - 1)) + t + 3 := by
    have : (((4 * (D * (D - 1)) + t + 3 : ℕ) : ℝ)) = 4 * ((D * (D - 1) : ℕ) : ℝ) + t + 3 := by
      push_cast; ring
    rw [this, hdR]
  have hh1lo : (4 * (E * (E - 1)) + t + 3) / 16 ≤ (h1 : ℝ) := by
    rw [← hnum, ← hh1]; exact Nat.le_ceil _
  have hh1hi : (h1 : ℝ) < (4 * (E * (E - 1)) + t + 3) / 16 + 1 := by
    rw [← hnum, ← hh1]; exact Nat.ceil_lt_add_one (by positivity)
  have hh2R : (h2 : ℝ) = 6 * (E - 1) + t := by
    rw [← hh2]; push_cast [Nat.cast_sub hD1]; rfl
  have hh10 : (0 : ℝ) ≤ h1 := Nat.cast_nonneg _
  have hh20 : (0 : ℝ) ≤ h2 := Nat.cast_nonneg _
  have hhlo : (h1 : ℝ) ≤ h := by rw [← hh]; exact_mod_cast le_max_left h1 h2
  have hhhi : (h : ℝ) ≤ h1 + h2 := by
    rw [← hh, Nat.cast_max]
    exact max_le (by linarith) (by linarith)
  have hEE : X / 2 ≤ E * (E - 1) := aux_EE E hE2
  have hEE' : E * (E - 1) ≤ X := aux_EE' E (by linarith)
  have hhX : X / 8 ≤ (h : ℝ) := by linarith
  have hKX : K * X = X / 4 + K1 * X / 16 + 3 * X / 16 + X + 6 * X + K1 * X := by
    rw [hK]; ring
  have hhK : (h : ℝ) ≤ K * X := by
    rw [hKX]; linarith
  have hh1' : (1 : ℝ) ≤ h := by linarith
  have h7 : 7 ≤ 72 * (64 * h) := by
    have : 1 ≤ h := by exact_mod_cast hh1'
    omega
  have hN : ((8 * r * (72 * (64 * h) - 7) : ℕ) : ℝ) = 8 * R * (4608 * h - 7) := by
    rw [Nat.cast_mul, Nat.cast_sub h7]; push_cast; ring
  rw [hN]
  have h60 : 0 < (2 : ℝ) ^ (60 * g) := by positivity
  have hR0 : 0 ≤ R := by linarith
  constructor
  · -- lower bound
    have hstep : 8 * R * (4600 * (X / 8)) ≤ 8 * R * (4608 * (h : ℝ) - 7) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    have hRX : 2 * g * (2 : ℝ) ^ (60 * g) ≤ R * X :=
      mul_le_mul hr1 hXlo h60.le hR0
    have hg0 : 0 ≤ g * (2 : ℝ) ^ (60 * g) := by positivity
    calc g * (2 : ℝ) ^ (60 * g) ≤ 4600 * (2 * g * (2 : ℝ) ^ (60 * g)) := by linarith
      _ ≤ 4600 * (R * X) := mul_le_mul_of_nonneg_left hRX (by norm_num)
      _ = 8 * R * (4600 * (X / 8)) := by ring
      _ ≤ 8 * R * (4608 * (h : ℝ) - 7) := hstep
  · -- upper bound
    have hRh : R * h ≤ R * (K * X) := mul_le_mul_of_nonneg_left hhK hR0
    have hstep : 8 * R * (4608 * (h : ℝ) - 7) ≤ 36864 * (R * (K * X)) := by
      have : 8 * R * (4608 * (h : ℝ) - 7) = 36864 * (R * h) - 56 * R := by ring
      linarith
    have hRX : R * X ≤ 3 * g * (2 ^ 30 * (2 : ℝ) ^ (60 * g)) :=
      mul_le_mul (by linarith) hXhi (by linarith) (by linarith)
    have e2 : R * (K * X) = K * (R * X) := by ring
    have hKRX : K * (R * X) ≤ K * (3 * g * (2 ^ 30 * (2 : ℝ) ^ (60 * g))) :=
      mul_le_mul_of_nonneg_left hRX hKpos.le
    calc 8 * R * (4608 * (h : ℝ) - 7) ≤ 36864 * (R * (K * X)) := hstep
      _ = 36864 * (K * (R * X)) := by rw [e2]
      _ ≤ 36864 * (K * (3 * g * (2 ^ 30 * (2 : ℝ) ^ (60 * g)))) :=
          mul_le_mul_of_nonneg_left hKRX (by norm_num)
      _ = 36864 * K * 3 * 2 ^ 30 * (g * (2 : ℝ) ^ (60 * g)) := by ring


lemma aux_L1 (L : ℝ) (hL : 1 ≤ L) (P : ℝ) (hP : 1 ≤ P) : 1 ≤ L * P := by nlinarith

lemma logb23 : 0 < Real.logb 2 3 ∧ Real.logb 2 3 < 2 := by
  constructor
  · apply Real.logb_pos (by norm_num) (by norm_num)
  · rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
    norm_num

lemma binSG_bounds (p0 : ℝ) (hp0 : 0 < p0) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : ℝ, 1 ≤ g →
      g ^ 2 * (2 : ℝ) ^ (85 * g / (2 * Real.log 2)) ≤ (BinSG g p0 : ℝ) ∧
        (BinSG g p0 : ℝ) ≤ C * (g ^ 2 * (2 : ℝ) ^ (85 * g / (2 * Real.log 2))) := by
  have hθ := theta_pos p0 hp0
  set θ := thetaPar p0 with hθdef
  set K2 : ℝ := 40 + 8 / θ with hK2
  have hK2pos : 0 < K2 := by positivity
  refine ⟨5377 * 121 * K2 * 2 ^ 289, by positivity, ?_⟩
  intro g hg
  have hl2 := log2_pos
  have hl2lt := log2_lt
  have hl2gt : 0.69 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  set u := g / Real.log 2 with hu
  have hu2 : u * Real.log 2 = g := div_mul_cancel₀ g hl2.ne'
  have hupos : 0 < u := div_pos (by linarith) hl2
  have hgu : g ≤ u := by
    have : u * Real.log 2 ≤ u * 1 := mul_le_mul_of_nonneg_left (by linarith) hupos.le
    linarith
  have hug : u ≤ 1.45 * g := by
    have : 0.69 * u ≤ Real.log 2 * u := mul_le_mul_of_nonneg_right hl2gt.le hupos.le
    linarith
  have hL1 : (5 / 4) * (6 + u) ≤ (ellOf g : ℝ) := Nat.le_ceil _
  have hL2 : (ellOf g : ℝ) < (5 / 4) * (6 + u) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hW : 85 * g / (2 * Real.log 2) = 85 / 2 * u := by
    rw [hu]; field_simp
  rw [hW]
  unfold BinSG mSG
  rw [← hθdef]
  generalize ellOf g = ℓ at hL1 hL2 ⊢
  set L : ℝ := (ℓ : ℝ) with hLdef
  have hLg : g ≤ L := by linarith
  have hL1' : 1 ≤ L := by linarith
  have hLu : L ≤ 11 * g := by linarith
  have hℓ1 : 1 ≤ ℓ := by
    have : (1 : ℝ) ≤ (ℓ : ℝ) := hL1'
    exact_mod_cast this
  set W : ℝ := (2 : ℝ) ^ (85 / 2 * u) with hWdef
  have hW0 : 0 < W := by positivity
  set P : ℝ := (2 : ℝ) ^ (34 * ℓ) with hPdef
  have eP : P = (2 : ℝ) ^ (((34 * ℓ : ℕ)) : ℝ) := by rw [hPdef]; exact two_pow_nat _
  have hPlo : 2 ^ 255 * W ≤ P := by
    have e2 : (2 : ℝ) ^ 255 * W = (2 : ℝ) ^ ((255 : ℝ) + 85 / 2 * u) := by
      rw [hWdef, Real.rpow_add (by norm_num), Real.rpow_ofNat]
    rw [eP, e2]; apply rpow_le_of_le; push_cast; linarith
  have hPhi : P ≤ 2 ^ 289 * W := by
    have e2 : (2 : ℝ) ^ 289 * W = (2 : ℝ) ^ ((289 : ℝ) + 85 / 2 * u) := by
      rw [hWdef, Real.rpow_add (by norm_num), Real.rpow_ofNat]
    rw [eP, e2]; apply rpow_le_of_le; push_cast; linarith
  have hP1 : 1 ≤ P := by
    rw [hPdef]; exact one_le_pow₀ (by norm_num)
  have hPhalf : ((2 : ℝ) ^ (34 * ℓ - 1)) * 2 = P := by
    rw [hPdef, ← pow_succ]; congr 1; omega
  generalize hc : ⌈max ((L + 7) / θ) (17 * L + 7)⌉₊ = c
  have hcR0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hcR : (c : ℝ) ≤ (8 / θ + 25) * L := by
    rw [← hc]
    have h1 : (⌈max ((L + 7) / θ) (17 * L + 7)⌉₊ : ℝ) < max ((L + 7) / θ) (17 * L + 7) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : max ((L + 7) / θ) (17 * L + 7) ≤ (L + 7) / θ + (17 * L + 7) :=
      max_le (by linarith [show (0 : ℝ) ≤ 17 * L + 7 by linarith])
        (by linarith [show (0 : ℝ) ≤ (L + 7) / θ by positivity])
    have h3 : (L + 7) / θ ≤ 8 / θ * L := by
      rw [div_mul_eq_mul_div]; apply div_le_div_of_nonneg_right _ hθ.le; linarith
    have h4 : (8 / θ + 25) * L = 8 / θ * L + 25 * L := by ring
    linarith
  have hM : ((4 + c + (17 * ℓ + 5) * 2 ^ (34 * ℓ - 1) : ℕ) : ℝ) =
      4 + c + (17 * L + 5) * (P / 2) := by
    push_cast
    rw [← hPhalf]; ring
  set M : ℝ := ((4 + c + (17 * ℓ + 5) * 2 ^ (34 * ℓ - 1) : ℕ) : ℝ) with hMdef
  have hMlo : 17 * L * P / 2 ≤ M := by
    rw [hM]
    have e : (17 * L + 5) * (P / 2) = 17 * L * P / 2 + 5 / 2 * P := by ring
    linarith
  have hLP : 1 ≤ L * P := aux_L1 L hL1' P hP1
  have hMhi : M ≤ K2 * (L * P) := by
    rw [hM, hK2]
    have e1 : (17 * L + 5) * (P / 2) = 17 / 2 * (L * P) + 5 / 2 * P := by ring
    have hLLP : L ≤ L * P := by
      have := mul_le_mul_of_nonneg_left hP1 (by linarith : (0 : ℝ) ≤ L)
      linarith
    have e2 : (8 / θ + 25) * L ≤ (8 / θ + 25) * (L * P) :=
      mul_le_mul_of_nonneg_left hLLP (by positivity)
    have e3 : P ≤ L * P := by
      have := mul_le_mul_of_nonneg_right hL1' (by linarith : (0 : ℝ) ≤ P)
      linarith
    have e4 : (40 + 8 / θ) * (L * P) = 8 / θ * (L * P) + 25 * (L * P) + 15 * (L * P) := by ring
    have e5 : (8 / θ + 25) * (L * P) = 8 / θ * (L * P) + 25 * (L * P) := by ring
    linarith
  have hM2 : 2 ≤ M := by
    have e : 17 * L * P / 2 = 17 / 2 * (L * P) := by ring
    linarith
  have ⟨hlb0, hlb2⟩ := logb23
  -- final
  have hB1 : 16 * L * (336 * M - 2 + Real.logb 2 3) ≤
      (⌈16 * L * (336 * M - 2 + Real.logb 2 3)⌉₊ : ℝ) := Nat.le_ceil _
  have hB2 : (⌈16 * L * (336 * M - 2 + Real.logb 2 3)⌉₊ : ℝ) <
      16 * L * (336 * M - 2 + Real.logb 2 3) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (by positivity) (by linarith))
  constructor
  · -- lower bound
    have hLL : g ^ 2 ≤ L * L := by
      rw [sq]; exact mul_le_mul hLg hLg (by linarith) (by linarith)
    have hstep : 16 * L * (335 * M) ≤ 16 * L * (336 * M - 2 + Real.logb 2 3) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    have hstep2 : 16 * L * (335 * (17 * L * P / 2)) ≤ 16 * L * (335 * M) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    have hstep3 : g ^ 2 * W ≤ L * L * P := by
      have : g ^ 2 * W ≤ L * L * (2 ^ 255 * W) := by
        have h' : W ≤ 2 ^ 255 * W := le_mul_of_one_le_left hW0.le (by norm_num)
        calc g ^ 2 * W ≤ L * L * W := mul_le_mul_of_nonneg_right hLL hW0.le
          _ ≤ L * L * (2 ^ 255 * W) := mul_le_mul_of_nonneg_left h' (by positivity)
      calc g ^ 2 * W ≤ L * L * (2 ^ 255 * W) := this
        _ ≤ L * L * P := mul_le_mul_of_nonneg_left hPlo (by positivity)
    have e : 16 * L * (335 * (17 * L * P / 2)) = 45560 * (L * L * P) := by ring
    have hLLP : 0 ≤ L * L * P := by positivity
    linarith
  · -- upper bound
    have hstep : 16 * L * (336 * M - 2 + Real.logb 2 3) + 1 ≤ 5377 * (L * M) := by
      have hLM : 1 ≤ L * M := aux_L1 L hL1' M (by linarith)
      have h1 : 16 * L * (336 * M - 2 + Real.logb 2 3) ≤ 16 * L * (336 * M) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : 16 * L * (336 * M) = 5376 * (L * M) := by ring
      linarith
    have hstep2 : L * M ≤ L * (K2 * (L * P)) := mul_le_mul_of_nonneg_left hMhi (by positivity)
    have hstep3 : L * L * P ≤ (11 * g) * (11 * g) * (2 ^ 289 * W) := by
      apply mul_le_mul (mul_le_mul hLu hLu (by positivity) (by positivity)) hPhi (by positivity)
        (by positivity)
    have e1 : L * (K2 * (L * P)) = K2 * (L * L * P) := by ring
    have e2 : K2 * ((11 * g) * (11 * g) * (2 ^ 289 * W)) =
        121 * K2 * 2 ^ 289 * (g ^ 2 * W) := by ring
    have hK2s : K2 * (L * L * P) ≤ K2 * ((11 * g) * (11 * g) * (2 ^ 289 * W)) :=
      mul_le_mul_of_nonneg_left hstep3 hK2pos.le
    calc (⌈16 * L * (336 * M - 2 + Real.logb 2 3)⌉₊ : ℝ)
        ≤ 16 * L * (336 * M - 2 + Real.logb 2 3) + 1 := hB2.le
      _ ≤ 5377 * (L * M) := hstep
      _ ≤ 5377 * (L * (K2 * (L * P))) := mul_le_mul_of_nonneg_left hstep2 (by norm_num)
      _ = 5377 * (K2 * (L * L * P)) := by rw [e1]
      _ ≤ 5377 * (K2 * ((11 * g) * (11 * g) * (2 ^ 289 * W))) :=
          mul_le_mul_of_nonneg_left hK2s (by norm_num)
      _ = 5377 * 121 * K2 * 2 ^ 289 * (g ^ 2 * W) := by rw [e2]; ring

end A4S8

open A4S8 in
open Filter Asymptotics in
theorem solution :
    (∀ g : ℝ, 0 < g → BoutOurs g < BoutSG g) ∧
    (∀ p0 : ℝ, 0 < p0 →
      (fun g : ℝ => (BinOurs g p0 : ℝ)) =Θ[atTop] (fun g : ℝ => g * (2 : ℝ) ^ (60 * g)) ∧
      (fun g : ℝ => (BinSG g p0 : ℝ)) =Θ[atTop]
        (fun g : ℝ => g ^ 2 * (2 : ℝ) ^ (85 * g / (2 * Real.log 2))) ∧
      Tendsto (fun g : ℝ => (BinOurs g p0 : ℝ) / (BinSG g p0 : ℝ)) atTop (nhds 0)) ∧
    (60 : ℝ) < 85 / (2 * Real.log 2) := by
  refine ⟨part1, fun p0 hp0 => ?_, part4⟩
  obtain ⟨C1, hC1, hb1⟩ := binOurs_bounds p0 hp0
  obtain ⟨C2, hC2, hb2⟩ := binSG_bounds p0 hp0
  have hev : ∀ᶠ g : ℝ in atTop, 1 ≤ g := eventually_ge_atTop 1
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · apply IsBigO.of_bound C1
    filter_upwards [hev] with g hg
    have hg0 : (0 : ℝ) ≤ g * (2 : ℝ) ^ (60 * g) := by positivity
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hg0]
    exact (hb1 g hg).2
  · apply IsBigO.of_bound 1
    filter_upwards [hev] with g hg
    have hg0 : (0 : ℝ) ≤ g * (2 : ℝ) ^ (60 * g) := by positivity
    rw [Real.norm_of_nonneg hg0, Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
    exact (hb1 g hg).1
  · apply IsBigO.of_bound C2
    filter_upwards [hev] with g hg
    have hg0 : (0 : ℝ) ≤ g ^ 2 * (2 : ℝ) ^ (85 * g / (2 * Real.log 2)) := by positivity
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hg0]
    exact (hb2 g hg).2
  · apply IsBigO.of_bound 1
    filter_upwards [hev] with g hg
    have hg0 : (0 : ℝ) ≤ g ^ 2 * (2 : ℝ) ^ (85 * g / (2 * Real.log 2)) := by positivity
    rw [Real.norm_of_nonneg hg0, Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
    exact (hb2 g hg).1
  · -- the ratio tends to zero
    have hup : Tendsto (fun g : ℝ => C1 / g) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    · filter_upwards [hev] with g hg
      positivity
    · filter_upwards [hev] with g hg
      obtain ⟨_, hO⟩ := hb1 g hg
      obtain ⟨hS, _⟩ := hb2 g hg
      have hg0 : 0 < g := by linarith
      have hW : 0 < (2 : ℝ) ^ (85 * g / (2 * Real.log 2)) := by positivity
      have hSpos : 0 < (BinSG g p0 : ℝ) := lt_of_lt_of_le (by positivity) hS
      have hexp : (2 : ℝ) ^ (60 * g) ≤ (2 : ℝ) ^ (85 * g / (2 * Real.log 2)) := by
        apply rpow_le_of_le
        have h4 := part4
        have : 85 * g / (2 * Real.log 2) = 85 / (2 * Real.log 2) * g := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right h4.le hg0.le
      rw [div_le_div_iff₀ hSpos hg0]
      calc (BinOurs g p0 : ℝ) * g ≤ C1 * (g * (2 : ℝ) ^ (60 * g)) * g :=
            mul_le_mul_of_nonneg_right hO hg0.le
        _ ≤ C1 * (g * (2 : ℝ) ^ (85 * g / (2 * Real.log 2))) * g := by
            apply mul_le_mul_of_nonneg_right _ hg0.le
            apply mul_le_mul_of_nonneg_left _ hC1.le
            exact mul_le_mul_of_nonneg_left hexp hg0.le
        _ = C1 * (g ^ 2 * (2 : ℝ) ^ (85 * g / (2 * Real.log 2))) := by ring
        _ ≤ C1 * (BinSG g p0 : ℝ) := mul_le_mul_of_nonneg_left hS hC1.le
