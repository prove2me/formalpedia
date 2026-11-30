-- Prove2me | solution 1 for HOTrap.theorem_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:22:11.231187+00:00
-- url     : https://prove2.me/submissions/aac5873c-7bd2-4bb1-b810-9238706c510b

import Definitions.hex_bf.hex_89.Def_HTrap41_U2
import Definitions.hex_56.hex_f0.Def_HTrap41_U3
namespace HT
open Finset
lemma algcost_one_le_L (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) : 1 ≤ 1 + Real.log (1 / ε) := by
  have : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  linarith
def algcostH (d' m : ℕ) (β cG s : ℝ) (P : Par) : Prop :=
  P.d' = d' ∧ P.m = m ∧ P.β = β ∧ 0 ≤ P.L ∧ 0 < P.ε ∧ P.ε < 1 ∧ 0 < P.r0 ∧
    P.L * P.r0 ^ ((P.m:ℝ) + P.β) / P.ε ≤ cG * (1 / P.ε) ^ s
lemma algcost_T (d' m : ℕ) (β cG s : ℝ) (hβ : 0 < β) (hcG : 0 ≤ cG) (hs : 0 ≤ s) :
    ∃ cT : ℝ, 0 < cT ∧ ∀ P : Par, algcostH d' m β cG s P →
      ((P.T:ℝ) + 1) ≤ cT * (1 + Real.log (1 / P.ε)) := by
  have ha : 0 < (m:ℝ) + β := by positivity
  set cK := 8 * ((d' + 1 : ℕ) : ℝ) * tE (d' + 1) m * cG with hcK
  have hcK0 : 0 ≤ cK := by have := algcost_tE_nonneg (d' + 1) m; positivity
  have hl32 : 0 < Real.log (3 / 2:ℝ) := Real.log_pos (by norm_num)
  set q := (Real.log (1 + cK) + s) / (((m:ℝ) + β) * Real.log (3 / 2)) with hq
  have hq0 : 0 ≤ q := by
    have := Real.log_nonneg (by linarith : (1:ℝ) ≤ 1 + cK); positivity
  refine ⟨((d' + 1 : ℕ) : ℝ) * (1 + q) + 1, by positivity, ?_⟩
  rintro P ⟨rfl, rfl, rfl, hL, hε0, hε1, hr0, hG⟩
  set a := (P.m:ℝ) + P.β with hadef
  set G := P.L * P.r0 ^ a / P.ε with hGdef
  have hG0 : 0 ≤ G := by positivity
  have htE := algcost_tE_nonneg P.d P.m
  set Y := 8 * (P.d:ℝ) * tE P.d P.m * G with hY
  have hY0 : 0 ≤ Y := by positivity
  have hYle : Y ≤ cK * (1 + Real.log (1 / P.ε)) ^ 0 * (1 / P.ε) ^ s := by
    rw [pow_zero, mul_one, hcK, hY, mul_assoc _ cG]
    exact mul_le_mul_of_nonneg_left hG (by positivity)
  obtain ⟨n, hn1, hn2⟩ := algcost_pow_between (3 / 2) ((1 + Y) ^ (1 / a)) (by norm_num)
    (Real.one_le_rpow (by linarith) (by positivity))
  have hK : P.K0 ≤ n := by
    apply algcost_K0_le P hβ hL hε0 hr0 n
    calc 8 * (P.d:ℝ) * tE P.d P.m * G = Y := rfl
      _ ≤ 1 + Y := by linarith
      _ = ((1 + Y) ^ (1 / a)) ^ a := by
          rw [← Real.rpow_mul (by linarith), one_div_mul_cancel ha.ne', Real.rpow_one]
      _ ≤ ((3 / 2:ℝ) ^ n) ^ a := Real.rpow_le_rpow (by positivity) hn1 ha.le
  have hnlog := algcost_nat_le_log (3 / 2) ((1 + Y) ^ (1 / a)) n (by norm_num) (by positivity) hn2
  rw [Real.log_rpow (by linarith)] at hnlog
  have hlog := algcost_log_bound P.ε cK s Y 0 hε0 hε1 hcK0 hs hY0 hYle
  have hl1 := algcost_one_le_L P.ε hε0 hε1
  set l := 1 + Real.log (1 / P.ε) with hl
  have hn' : (n:ℝ) ≤ 1 + q * l := by
    have : 1 / a * Real.log (1 + Y) / Real.log (3 / 2) ≤ q * l := by
      rw [hq, show 1 / a * Real.log (1 + Y) / Real.log (3 / 2) = Real.log (1 + Y) / (a * Real.log (3 / 2)) by
        field_simp, div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      push_cast at hlog; linarith
    linarith
  have hT : (P.T:ℝ) = ((P.d' + 1 : ℕ):ℝ) * P.K0 := by simp [Par.T]
  have hKr : (P.K0:ℝ) ≤ n := by exact_mod_cast hK
  rw [hT]
  have h1 : ((P.d' + 1 : ℕ):ℝ) * P.K0 ≤ ((P.d' + 1 : ℕ):ℝ) * (1 + q * l) :=
    mul_le_mul_of_nonneg_left (hKr.trans hn') (by positivity)
  have h2 : ((P.d' + 1 : ℕ):ℝ) * 1 ≤ ((P.d' + 1 : ℕ):ℝ) * l := mul_le_mul_of_nonneg_left hl1 (by positivity)
  nlinarith
lemma algcost_J (d' m : ℕ) (β cG s : ℝ) (hβ : 0 < β) (hcG : 0 ≤ cG) (hs : 0 ≤ s) :
    ∃ cJ : ℝ, 0 < cJ ∧ ∀ P : Par, algcostH d' m β cG s P → ∃ nJ : ℕ, (∀ t, P.J t ≤ nJ) ∧
      (2:ℝ) ^ nJ ≤ 2 * (1 + 384 * ((P.T:ℝ) + 1) * tE P.d' (P.m + 1) *
        (P.L * P.r0 ^ ((P.m:ℝ) + P.β) / P.ε)) ^ (1 / P.ν) ∧
      ((nJ:ℝ) + 1) ≤ cJ * (1 + Real.log (1 / P.ε)) := by
  obtain ⟨cT, hcT, hT⟩ := algcost_T d' m β cG s hβ hcG hs
  have hν : 0 < (m:ℝ) + 1 + β := by positivity
  have htE := algcost_tE_nonneg d' (m + 1)
  set cX := 384 * tE d' (m + 1) * cT * cG with hcX
  have hcX0 : 0 ≤ cX := by positivity
  have hl2 : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  set q := (Real.log (1 + cX) + 1 + s) / (((m:ℝ) + 1 + β) * Real.log 2) with hq
  have hq0 : 0 ≤ q := by
    have := Real.log_nonneg (by linarith : (1:ℝ) ≤ 1 + cX); positivity
  refine ⟨2 + q, by positivity, ?_⟩
  intro P hP
  have hTP := hT P hP
  obtain ⟨rfl, rfl, rfl, hL, hε0, hε1, hr0, hG⟩ := hP
  have hνP : P.ν = (P.m:ℝ) + 1 + P.β := rfl
  set a := (P.m:ℝ) + P.β with hadef
  set G := P.L * P.r0 ^ a / P.ε with hGdef
  have hG0 : 0 ≤ G := by positivity
  have hl1 := algcost_one_le_L P.ε hε0 hε1
  set l := 1 + Real.log (1 / P.ε) with hl
  set X := 384 * ((P.T:ℝ) + 1) * tE P.d' (P.m + 1) * G with hX
  have hX0 : 0 ≤ X := by positivity
  have hXle : X ≤ cX * l ^ 1 * (1 / P.ε) ^ s := by
    rw [pow_one, hX, hcX]
    have : 384 * ((P.T:ℝ) + 1) * tE P.d' (P.m + 1) * G ≤ 384 * (cT * l) * tE P.d' (P.m + 1) * (cG * (1 / P.ε) ^ s) := by
      gcongr
    linarith
  obtain ⟨n, hn1, hn2⟩ := algcost_pow_between 2 ((1 + X) ^ (1 / P.ν)) (by norm_num)
    (Real.one_le_rpow (by linarith) (by rw [hνP]; positivity))
  refine ⟨n, fun t => algcost_J_le P hβ hL hε0 hr0 t n ?_, hn2, ?_⟩
  · calc 384 * ((P.T:ℝ) + 1) * tE P.d' (P.m + 1) * G = X := rfl
      _ ≤ 1 + X := by linarith
      _ = ((1 + X) ^ (1 / P.ν)) ^ P.ν := by
          rw [← Real.rpow_mul (by linarith), one_div_mul_cancel (by rw [hνP]; positivity), Real.rpow_one]
      _ ≤ ((2:ℝ) ^ n) ^ P.ν := Real.rpow_le_rpow (by positivity) hn1 (by rw [hνP]; positivity)
  · have hnlog := algcost_nat_le_log 2 ((1 + X) ^ (1 / P.ν)) n (by norm_num) (by positivity) hn2
    rw [Real.log_rpow (by linarith)] at hnlog
    have hlog := algcost_log_bound P.ε cX s X 1 hε0 hε1 hcX0 hs hX0 hXle
    have : 1 / P.ν * Real.log (1 + X) / Real.log 2 ≤ q * l := by
      rw [hq, show 1 / P.ν * Real.log (1 + X) / Real.log 2 = Real.log (1 + X) / (P.ν * Real.log 2) by
        field_simp, div_mul_eq_mul_div, hνP]
      apply div_le_div_of_nonneg_right _ (by positivity)
      push_cast at hlog; linarith
    nlinarith
lemma algcost_log_le_self (x : ℝ) (hx : 0 < x) : Real.log x ≤ x := by
  have := Real.log_le_sub_one_of_pos hx; linarith
lemma algcost_theta (d' m : ℕ) (β cG s : ℝ) (hβ : 0 < β) (hcG : 0 ≤ cG) (hs : 0 ≤ s) :
    ∃ cW : ℝ, 0 < cW ∧ ∀ P : Par, algcostH d' m β cG s P → 0 < P.ρ → P.ρ < 1 →
      Real.log (2 / P.theta) ≤ cW * (1 + Real.log (1 / P.ε)) * (1 + Real.log (1 / P.ρ)) := by
  obtain ⟨cT, hcT, hT⟩ := algcost_T d' m β cG s hβ hcG hs
  obtain ⟨cJ, hcJ, hJ⟩ := algcost_J d' m β cG s hβ hcG hs
  set cA := 4 + cT + cJ + (d':ℝ) * ((m:ℝ) + 2) + (d':ℝ) * cJ with hcA
  have hcA0 : 0 < cA := by positivity
  refine ⟨cA + 1, by positivity, ?_⟩
  intro P hP hρ0 hρ1
  have hTP := hT P hP
  obtain ⟨nJ, hJt, -, hnJ⟩ := hJ P hP
  obtain ⟨rfl, rfl, rfl, hL, hε0, hε1, hr0, hG⟩ := hP
  have hl1 := algcost_one_le_L P.ε hε0 hε1
  set l := 1 + Real.log (1 / P.ε) with hl
  have hlρ0 : 0 ≤ Real.log (1 / P.ρ) := Real.log_nonneg (by rw [le_div_iff₀ hρ0]; linarith)
  set lρ := 1 + Real.log (1 / P.ρ) with hlρ
  have hcard : Fintype.card P.SIdx ≤
      (P.T + 1) * ((nJ + 1) * (2 * ((P.m + 2) ^ P.d' * (2 ^ P.d') ^ nJ))) := by
    simp only [Par.SIdx, Par.EIdx, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_pi, prod_const, card_univ]
    calc _ ≤ ∑ x : Fin P.T, (nJ + 1) * (2 * ((P.m + 2) ^ P.d' * (2 ^ P.d') ^ nJ)) := by
          apply sum_le_sum; intro x _
          calc _ ≤ ∑ y : Fin (P.J x + 1), 2 * ((P.m + 2) ^ P.d' * (2 ^ P.d') ^ nJ) := by
                apply sum_le_sum; intro y _
                have hy : (y:ℕ) ≤ nJ := (Nat.lt_succ_iff.mp y.isLt).trans (hJt x)
                have h3 : (P.m + 1) * 2 ^ (y:ℕ) + 1 ≤ (P.m + 2) * 2 ^ nJ := by
                  have h1 : 2 ^ (y:ℕ) ≤ 2 ^ nJ := Nat.pow_le_pow_right (by norm_num) hy
                  have h2 : 1 ≤ 2 ^ nJ := Nat.one_le_two_pow
                  nlinarith
                calc 2 * ((P.m + 1) * 2 ^ (y:ℕ) + 1) ^ P.d' ≤ 2 * ((P.m + 2) * 2 ^ nJ) ^ P.d' := by
                      gcongr
                  _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm nJ]
            _ = (P.J x + 1) * (2 * ((P.m + 2) ^ P.d' * (2 ^ P.d') ^ nJ)) := by simp
            _ ≤ _ := by gcongr; exact hJt x
      _ = P.T * ((nJ + 1) * (2 * ((P.m + 2) ^ P.d' * (2 ^ P.d') ^ nJ))) := by simp
      _ ≤ _ := by gcongr; omega
  unfold Par.theta
  set c := Fintype.card P.SIdx with hc
  rcases Nat.eq_zero_or_pos c with hc0 | hc0
  · rw [hc0]; simp only [Nat.cast_zero, div_zero, Real.log_zero]; positivity
  · have hcpos : (0:ℝ) < c := by exact_mod_cast hc0
    have e : 2 / (P.ρ / (c:ℝ)) = (2 * c) * (1 / P.ρ) := by field_simp
    rw [e, Real.log_mul (by positivity) (by positivity)]
    have hc' : 2 * (c:ℝ) ≤ 4 * (((P.T:ℝ) + 1) * (((nJ:ℝ) + 1) *
        (((P.m:ℝ) + 2) ^ P.d' * ((2:ℝ) ^ P.d') ^ nJ))) := by
      have := (Nat.cast_le (α := ℝ)).mpr hcard; push_cast at this; linarith
    have hlog1 : Real.log (2 * c) ≤ cA * l := by
      have hl2 : Real.log 2 ≤ 1 := by
        have := algcost_log_le_self 2 (by norm_num)
        have := Real.log_two_lt_d9; linarith
      have hlm : Real.log ((P.m:ℝ) + 2) ≤ (P.m:ℝ) + 2 := algcost_log_le_self _ (by positivity)
      have hlT : Real.log ((P.T:ℝ) + 1) ≤ (P.T:ℝ) + 1 := algcost_log_le_self _ (by positivity)
      have hlN : Real.log ((nJ:ℝ) + 1) ≤ (nJ:ℝ) + 1 := algcost_log_le_self _ (by positivity)
      have hl4 : Real.log (4:ℝ) ≤ 4 := algcost_log_le_self _ (by positivity)
      calc Real.log (2 * c) ≤ Real.log (4 * (((P.T:ℝ) + 1) * (((nJ:ℝ) + 1) *
            (((P.m:ℝ) + 2) ^ P.d' * ((2:ℝ) ^ P.d') ^ nJ)))) := Real.log_le_log (by positivity) hc'
        _ = Real.log 4 + (Real.log ((P.T:ℝ) + 1) + (Real.log ((nJ:ℝ) + 1) +
            ((P.d':ℝ) * Real.log ((P.m:ℝ) + 2) + (nJ:ℝ) * ((P.d':ℝ) * Real.log 2)))) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
            Real.log_pow, Real.log_pow, Real.log_pow]
        _ ≤ 4 * l + (cT * l + (cJ * l + ((P.d':ℝ) * ((P.m:ℝ) + 2) * l + (P.d':ℝ) * (cJ * l)))) := by
          have h1 : (P.d':ℝ) * Real.log ((P.m:ℝ) + 2) ≤ (P.d':ℝ) * ((P.m:ℝ) + 2) * l := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (hlm.trans (le_mul_of_one_le_right (by positivity) hl1))
              (by positivity)
          have h2 : (nJ:ℝ) * ((P.d':ℝ) * Real.log 2) ≤ (P.d':ℝ) * (cJ * l) := by
            calc (nJ:ℝ) * ((P.d':ℝ) * Real.log 2) ≤ (nJ:ℝ) * ((P.d':ℝ) * 1) := by gcongr
              _ = (P.d':ℝ) * (nJ:ℝ) := by ring
              _ ≤ (P.d':ℝ) * (cJ * l) := by gcongr; linarith
          linarith
        _ = cA * l := by rw [hcA]; ring
    have hll : l ≤ l * lρ := le_mul_of_one_le_right (by linarith) (by linarith)
    have hll2 : Real.log (1 / P.ρ) ≤ l * lρ := by
      have : lρ ≤ l * lρ := le_mul_of_one_le_left (by linarith) hl1
      linarith
    have hll3 : cA * l ≤ cA * (l * lρ) := mul_le_mul_of_nonneg_left hll hcA0.le
    calc Real.log (2 * c) + Real.log (1 / P.ρ) ≤ cA * (l * lρ) + l * lρ := by linarith
      _ = (cA + 1) * l * lρ := by ring
lemma algcost_final (T1 N1 W G l lρ u cT cJ cW cG cD c1 e χ s : ℝ) (N : ℕ)
    (hT1 : 1 ≤ T1) (hT : T1 ≤ cT * l) (hN1 : 1 ≤ N1) (hN : N1 ≤ cJ * l) (hW1 : 1 ≤ W)
    (hW : W ≤ cW * l * lρ) (hG0 : 0 ≤ G) (hG : G ≤ cG * u ^ s) (hu : 1 ≤ u) (hl : 1 ≤ l)
    (hlρ : 1 ≤ lρ) (hχ : 0 ≤ χ) (hχN : χ ≤ N) (hs : 0 ≤ s) (hcD : 0 ≤ cD) (hc1 : 0 ≤ c1)
    (he : 0 ≤ e) (hcG : 0 ≤ cG) (hcT : 0 ≤ cT) (hcJ : 0 ≤ cJ) (hcW : 0 ≤ cW) :
    T1 * (c1 * (N1 * (1 + cD * W * N1 * T1 * G) ^ χ) + e) ≤
      cT * (c1 * cJ * ((1 + cD) * (1 + cG)) ^ χ * (cW * cJ * cT) ^ N + e) * u ^ (s * χ) *
        l ^ (3 * N + 2) * lρ ^ (3 * N + 2) := by
  have hW0 : 0 ≤ W := by linarith
  have hN0 : 0 ≤ N1 := by linarith
  have hT0 : 0 ≤ T1 := by linarith
  have hl0 : 0 ≤ l := by linarith
  have hlρ0 : 0 ≤ lρ := by linarith
  have hu0 : 0 ≤ u := by linarith
  set Z := W * N1 * T1 with hZ
  have hZ1 : 1 ≤ Z := by
    have : 1 ≤ W * N1 := one_le_mul_of_one_le_of_one_le hW1 hN1
    exact one_le_mul_of_one_le_of_one_le this hT1
  have hZ0 : 0 ≤ Z := by linarith
  have hus : 1 ≤ u ^ s := Real.one_le_rpow hu hs
  have h1 : 1 + cD * W * N1 * T1 * G ≤ ((1 + cD) * (1 + cG)) * (Z * u ^ s) := by
    have a1 : 1 + cD * W * N1 * T1 * G ≤ (1 + cD) * Z * (1 + G) := by
      have e1 : cD * W * N1 * T1 * G = cD * Z * G := by rw [hZ]; ring
      rw [e1]
      have := mul_nonneg hcD hZ0
      have := mul_nonneg hZ0 hG0
      nlinarith
    have a2 : 1 + G ≤ (1 + cG) * u ^ s := by nlinarith
    calc _ ≤ (1 + cD) * Z * (1 + G) := a1
      _ ≤ (1 + cD) * Z * ((1 + cG) * u ^ s) := by gcongr
      _ = _ := by ring
  set K := ((1 + cD) * (1 + cG)) ^ χ with hK
  set V := u ^ (s * χ) with hV
  have h2 : (1 + cD * W * N1 * T1 * G) ^ χ ≤ K * (Z ^ χ * V) := by
    calc _ ≤ (((1 + cD) * (1 + cG)) * (Z * u ^ s)) ^ χ :=
          Real.rpow_le_rpow (by positivity) h1 hχ
      _ = _ := by
          rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hZ0 (by positivity),
            ← Real.rpow_mul hu0]
  have h3 : Z ^ χ ≤ Z ^ N := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hZ1 hχN
  have h4 : Z ≤ (cW * cJ * cT) * (l ^ 3 * lρ) := by
    calc Z = W * N1 * T1 := rfl
      _ ≤ (cW * l * lρ) * (cJ * l) * (cT * l) := by gcongr
      _ = _ := by ring
  set M := (cW * cJ * cT) ^ N with hM
  have h5 : Z ^ N ≤ M * (l ^ (3 * N) * lρ ^ N) := by
    calc Z ^ N ≤ ((cW * cJ * cT) * (l ^ 3 * lρ)) ^ N := pow_le_pow_left₀ hZ0 h4 N
      _ = _ := by rw [hM, mul_pow (cW * cJ * cT) (l ^ 3 * lρ), mul_pow (l ^ 3) lρ, ← pow_mul]
  have hV1 : 1 ≤ V := Real.one_le_rpow hu (by positivity)
  have hK0 : 0 ≤ K := by positivity
  have hM0 : 0 ≤ M := by positivity
  have hX : (1 + cD * W * N1 * T1 * G) ^ χ ≤ K * (M * (l ^ (3 * N) * lρ ^ N) * V) := by
    calc _ ≤ K * (Z ^ χ * V) := h2
      _ ≤ K * (Z ^ N * V) := by gcongr
      _ ≤ K * (M * (l ^ (3 * N) * lρ ^ N) * V) := by gcongr
  have hX0 : 0 ≤ (1 + cD * W * N1 * T1 * G) ^ χ := by positivity
  have hl2 : l ≤ V * l ^ (3 * N + 2) * lρ ^ (3 * N + 2) := by
    have a1 : l ≤ l ^ (3 * N + 2) := by apply le_self_pow₀ hl; omega
    have a2 : 1 ≤ lρ ^ (3 * N + 2) := one_le_pow₀ hlρ
    have a3 : 1 ≤ V * lρ ^ (3 * N + 2) := one_le_mul_of_one_le_of_one_le hV1 a2
    calc l ≤ l ^ (3 * N + 2) := a1
      _ ≤ l ^ (3 * N + 2) * (V * lρ ^ (3 * N + 2)) := le_mul_of_one_le_right (by positivity) a3
      _ = _ := by ring
  calc T1 * (c1 * (N1 * (1 + cD * W * N1 * T1 * G) ^ χ) + e)
      ≤ (cT * l) * (c1 * ((cJ * l) * (K * (M * (l ^ (3 * N) * lρ ^ N) * V))) + e) := by
        gcongr
    _ = cT * c1 * cJ * K * M * V * (l ^ (3 * N + 2) * lρ ^ N) + cT * e * l := by ring
    _ ≤ cT * c1 * cJ * K * M * V * (l ^ (3 * N + 2) * lρ ^ (3 * N + 2)) +
        cT * e * (V * l ^ (3 * N + 2) * lρ ^ (3 * N + 2)) := by
        gcongr
        omega
    _ = _ := by ring
noncomputable def algcost_G (P : Par) : ℝ := P.L * P.r0 ^ ((P.m:ℝ) + P.β) / P.ε
noncomputable def algcost_cM (P : Par) : ℝ := 384 * lagC (P.m + 1) ^ P.d' * Real.sqrt (P.d:ℝ) ^ P.ν
noncomputable def algcost_D (P : Par) (c W : ℝ) (nJ : ℕ) : ℝ :=
  (384 * tE P.d' (P.m + 1) + c * algcost_cM P) * W * ((nJ:ℝ) + 1) * ((P.T:ℝ) + 1) * algcost_G P
lemma algcost_xi_pos (P : Par) (hε : 0 < P.ε) (hr0 : 0 < P.r0) (t : ℕ) : 0 < P.xi t := by
  have hr := algcost_rr_pos P hr0 t
  have hlc : 0 < lagC (P.m + 1) := by unfold lagC; positivity
  unfold Par.xi Par.tau Par.eps0 Par.Δs
  positivity
lemma algcost_Mg_nonneg (P : Par) (hL : 0 ≤ P.L) (hr0 : 0 < P.r0) (t ℓ : ℕ) : 0 ≤ P.Mg t ℓ := by
  have hr := algcost_rr_pos P hr0 t
  unfold Par.Mg Par.lam
  positivity
lemma algcost_D_props (P : Par) (hβ : 0 < P.β) (hL : 0 ≤ P.L) (hε : 0 < P.ε) (hr0 : 0 < P.r0)
    (c W : ℝ) (hc : 0 ≤ c) (hW : 1 ≤ W) (nJ : ℕ) (hJ : ∀ t, P.J t ≤ nJ) :
    0 ≤ algcost_D P c W nJ ∧
    384 * ((P.T:ℝ) + 1) * tE P.d' (P.m + 1) * (P.L * P.r0 ^ ((P.m:ℝ) + P.β) / P.ε) ≤
      algcost_D P c W nJ ∧
    ∀ t ℓ, c * W * (P.Mg t ℓ / P.xi t) ≤ algcost_D P c W nJ / ((2:ℝ) ^ ℓ) ^ P.ν := by
  have htE := algcost_tE_nonneg P.d' (P.m + 1)
  have hlc := algcost_lagC_nonneg (P.m + 1)
  have hG : 0 ≤ algcost_G P := by unfold algcost_G; positivity
  have hcM : 0 ≤ algcost_cM P := by unfold algcost_cM; positivity
  have hW0 : 0 ≤ W := by linarith
  have hT0 : (0:ℝ) ≤ (P.T:ℝ) + 1 := by positivity
  have hN1 : (1:ℝ) ≤ (nJ:ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) nJ]
  refine ⟨by unfold algcost_D; positivity, ?_, ?_⟩
  · have h1 : 384 * tE P.d' (P.m + 1) ≤ (384 * tE P.d' (P.m + 1) + c * algcost_cM P) * W * ((nJ:ℝ) + 1) := by
      have a : 1 ≤ W * ((nJ:ℝ) + 1) := one_le_mul_of_one_le_of_one_le hW hN1
      have b : 384 * tE P.d' (P.m + 1) ≤ 384 * tE P.d' (P.m + 1) + c * algcost_cM P := by
        have := mul_nonneg hc hcM; linarith
      calc 384 * tE P.d' (P.m + 1) ≤ 384 * tE P.d' (P.m + 1) + c * algcost_cM P := b
        _ ≤ (384 * tE P.d' (P.m + 1) + c * algcost_cM P) * (W * ((nJ:ℝ) + 1)) :=
          le_mul_of_one_le_right (by positivity) a
        _ = _ := by ring
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hT0 hG)
    have e1 : 384 * ((P.T:ℝ) + 1) * tE P.d' (P.m + 1) * (P.L * P.r0 ^ ((P.m:ℝ) + P.β) / P.ε) =
        384 * tE P.d' (P.m + 1) * (((P.T:ℝ) + 1) * algcost_G P) := by unfold algcost_G; ring
    have e2 : algcost_D P c W nJ = (384 * tE P.d' (P.m + 1) + c * algcost_cM P) * W * ((nJ:ℝ) + 1) *
        (((P.T:ℝ) + 1) * algcost_G P) := by unfold algcost_D; ring
    rw [e1, e2]; exact h2
  · intro t ℓ
    have hY : 0 < ((2:ℝ) ^ ℓ) ^ P.ν := by positivity
    have hm := algcost_Mg_xi P hβ hL hε hr0 t ℓ
    have hJt : (P.J t:ℝ) + 1 ≤ (nJ:ℝ) + 1 := by
      have h := hJ t
      have : P.J t + 1 ≤ nJ + 1 := by omega
      exact_mod_cast this
    calc c * W * (P.Mg t ℓ / P.xi t)
        ≤ c * W * (algcost_cM P * ((P.J t:ℝ) + 1) * ((P.T:ℝ) + 1) * algcost_G P / ((2:ℝ) ^ ℓ) ^ P.ν) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          unfold algcost_cM algcost_G; convert hm using 1
      _ = (c * W * algcost_cM P * ((P.J t:ℝ) + 1) * ((P.T:ℝ) + 1) * algcost_G P) / ((2:ℝ) ^ ℓ) ^ P.ν := by
          ring
      _ ≤ algcost_D P c W nJ / ((2:ℝ) ^ ℓ) ^ P.ν := by
          apply div_le_div_of_nonneg_right _ hY.le
          unfold algcost_D
          have a : c * algcost_cM P ≤ 384 * tE P.d' (P.m + 1) + c * algcost_cM P := by linarith
          have := mul_nonneg hc hcM
          calc c * W * algcost_cM P * ((P.J t:ℝ) + 1) * ((P.T:ℝ) + 1) * algcost_G P
              = (c * algcost_cM P) * W * ((P.J t:ℝ) + 1) * ((P.T:ℝ) + 1) * algcost_G P := by ring
            _ ≤ _ := by gcongr
lemma algcost_sqrt_le (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ≤ 1 + x := by
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith
theorem algcost_general (d' m : ℕ) (β cG s : ℝ) (hβ0 : 0 < β) (hcG : 0 ≤ cG) (hs : 0 ≤ s) :
    ∃ C : ℝ, ∃ k : ℕ, 0 < C ∧ ∀ P : Par, algcostH d' m β cG s P →
      ((P.T:ℝ) + 1 ≤ C * (1 + Real.log (1 / P.ε))) ∧
      (P.rand = false → ((P.machine P.detSampler).toBatchAlg.numQueries : ℝ) ≤
        C * (1 / P.ε) ^ (s * max ((d':ℝ) / ((m:ℝ) + 1 + β)) (1 / ((m:ℝ) + β))) *
          (1 + Real.log (1 / P.ε)) ^ k) ∧
      (P.rand = true → 0 < P.ρ → P.ρ < 1 → ((P.machine P.randSampler).toBatchAlg.numQueries : ℝ) ≤
        C * (1 / P.ε) ^ (s * max ((d':ℝ) / ((m:ℝ) + 1 + β)) (1 / ((m:ℝ) + β + 1 / 2))) *
          (1 + Real.log (1 / P.ε)) ^ k * (1 + Real.log (1 / P.ρ)) ^ k) := by
  obtain ⟨cT, hcT, hT⟩ := algcost_T d' m β cG s hβ0 hcG hs
  obtain ⟨cJ, hcJ, hJ⟩ := algcost_J d' m β cG s hβ0 hcG hs
  obtain ⟨cW, hcW, hW⟩ := algcost_theta d' m β cG s hβ0 hcG hs
  have hν0 : 0 < (m:ℝ) + 1 + β := by positivity
  set χd := max ((d':ℝ) / ((m:ℝ) + 1 + β)) (1 / ((m:ℝ) + β)) with hχd
  set χr := max ((d':ℝ) / ((m:ℝ) + 1 + β)) (1 / ((m:ℝ) + β + 1 / 2)) with hχr
  have hχd0 : 0 ≤ χd := le_max_of_le_left (by positivity)
  have hχr0 : 0 ≤ χr := le_max_of_le_left (by positivity)
  set N := ⌈χd⌉₊ + ⌈χr⌉₊ with hN
  have hχdN : χd ≤ (N:ℝ) := by
    have := Nat.le_ceil χd; rw [hN]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈χr⌉₊]
  have hχrN : χr ≤ (N:ℝ) := by
    have := Nat.le_ceil χr; rw [hN]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈χd⌉₊]
  have hlc := algcost_lagC_nonneg m
  have hlc1 := algcost_lagC_nonneg (m + 1)
  have htE := algcost_tE_nonneg d' (m + 1)
  set cq := (1 + lagC m) / (m.factorial : ℝ) with hcq
  have hcq0 : 0 ≤ cq := by positivity
  have hcb : 0 ≤ algcost_cb m := by unfold algcost_cb; have := algcost_lagD_nonneg m; positivity
  set cbR := algcost_cb m + cq with hcbR
  have hcbR0 : 0 ≤ cbR := by positivity
  set cMc := 384 * lagC (m + 1) ^ d' * Real.sqrt (((d' + 1 : ℕ):ℝ)) ^ ((m:ℝ) + 1 + β) with hcMc
  have hcMc0 : 0 ≤ cMc := by positivity
  set cDd := 384 * tE d' (m + 1) + cq * cMc with hcDd
  set cDr := 384 * tE d' (m + 1) + cbR * cMc with hcDr
  have hcDd0 : 0 ≤ cDd := by positivity
  have hcDr0 : 0 ≤ cDr := by positivity
  set c1 := 2 * ((m:ℝ) + 2) ^ (d' + 1) * 2 ^ (d' + 2) with hc1
  set e := ((m:ℝ) + 1) ^ (d' + 1) with he
  set Cd := cT * (c1 * cJ * ((1 + cDd) * (1 + cG)) ^ χd * (1 * cJ * cT) ^ N + e) with hCd
  set Cr := cT * (c1 * cJ * ((1 + cDr) * (1 + cG)) ^ χr * ((2 + 2 * cW) * cJ * cT) ^ N + e) with hCr
  have hCd0 : 0 ≤ Cd := by positivity
  have hCr0 : 0 ≤ Cr := by positivity
  refine ⟨cT + Cd + Cr, 3 * N + 2, by positivity, ?_⟩
  intro P hP
  have hTP := hT P hP
  obtain ⟨nJ, hJt, h2J, hnJ⟩ := hJ P hP
  have hWP := hW P hP
  obtain ⟨rfl, rfl, rfl, hL, hε0, hε1, hr0, hG⟩ := hP
  have hl1 := algcost_one_le_L P.ε hε0 hε1
  set l := 1 + Real.log (1 / P.ε) with hl
  have hu : 1 ≤ 1 / P.ε := by rw [le_div_iff₀ hε0]; linarith
  have hνP : P.ν = (P.m:ℝ) + 1 + P.β := rfl
  have hνpos : 0 < P.ν := hν0
  have hG0 : 0 ≤ algcost_G P := by unfold algcost_G; positivity
  have hGle : algcost_G P ≤ cG * (1 / P.ε) ^ s := hG
  have hT1 : (1:ℝ) ≤ (P.T:ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) P.T]
  have hN1 : (1:ℝ) ≤ (nJ:ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) nJ]
  have hcM : algcost_cM P = cMc := rfl
  have hepow : ((P.m:ℝ) + 1) ^ P.d = e := rfl
  have hVu : 0 ≤ (1 / P.ε) := by positivity
  have hfin : ∀ (c W lρ χ κ cw : ℝ), 0 ≤ c → 1 ≤ W → 1 ≤ lρ → 0 < κ → 0 ≤ χ → χ ≤ N →
      χ = max ((P.d':ℝ) / P.ν) κ → 0 ≤ cw → W ≤ cw * l * lρ →
      ∀ {Ω : Type} (sampler : Ω → P.SIdx → ℕ → ℕ),
      (∀ t ℓ, (P.nsub t ℓ : ℝ) ≤ 2 + (algcost_D P c W nJ / ((2:ℝ) ^ ℓ) ^ P.ν) ^ κ) →
      ((P.machine sampler).toBatchAlg.numQueries : ℝ) ≤
        cT * (c1 * cJ * ((1 + (384 * tE P.d' (P.m + 1) + c * cMc)) * (1 + cG)) ^ χ *
          (cw * cJ * cT) ^ N + e) * (1 / P.ε) ^ (s * χ) * l ^ (3 * N + 2) * lρ ^ (3 * N + 2) := by
    intro c W lρ χ κ cw hc hW1 hlρ hκ hχ0 hχN hχeq hcw hWle Ω sampler hn
    obtain ⟨hD0, hXD, -⟩ := algcost_D_props P hβ0 hL hε0 hr0 c W hc hW1 nJ hJt
    have h2 : (2:ℝ) ^ nJ ≤ 2 * (1 + algcost_D P c W nJ) ^ (1 / P.ν) := by
      refine h2J.trans ?_
      gcongr
    have hA := algcost_assemble P sampler (algcost_D P c W nJ) κ nJ hνpos hκ hD0 hJt h2 hn
    rw [← hχeq, hepow] at hA
    have hDeq : algcost_D P c W nJ =
        (384 * tE P.d' (P.m + 1) + c * cMc) * W * ((nJ:ℝ) + 1) * ((P.T:ℝ) + 1) * algcost_G P := by
      unfold algcost_D; rw [hcM]
    have hF := algcost_final ((P.T:ℝ) + 1) ((nJ:ℝ) + 1) W (algcost_G P) l lρ (1 / P.ε) cT cJ
      cw cG (384 * tE P.d' (P.m + 1) + c * cMc) c1 e χ s N
      hT1 hTP hN1 hnJ hW1 hWle hG0 hGle hu hl1 hlρ hχ0 hχN hs (by positivity) (by positivity)
      (by positivity) hcG hcT.le hcJ.le hcw
    refine hA.trans (le_of_eq_of_le ?_ hF)
    rw [hDeq, hc1]; ring
  refine ⟨?_, ?_, ?_⟩
  · calc (P.T:ℝ) + 1 ≤ cT * l := hTP
      _ ≤ (cT + Cd + Cr) * l := by gcongr; linarith
  · intro hr
    have hn : ∀ t ℓ, (P.nsub t ℓ : ℝ) ≤ 2 + (algcost_D P cq 1 nJ / ((2:ℝ) ^ ℓ) ^ P.ν) ^
        (1 / ((P.m:ℝ) + P.β)) := by
      intro t ℓ
      obtain ⟨-, -, hMD⟩ := algcost_D_props P hβ0 hL hε0 hr0 cq 1 hcq0 le_rfl nJ hJt
      have h1 := algcost_nsub_det P hr hβ0 t ℓ (algcost_xi_pos P hε0 hr0 t) (algcost_Mg_nonneg P hL hr0 t ℓ)
      refine h1.trans ?_
      gcongr
      · have := algcost_Mg_nonneg P hL hr0 t ℓ
        have := algcost_xi_pos P hε0 hr0 t
        positivity
      · have := hMD t ℓ; rw [mul_one] at this; exact this
    have hb := hfin cq 1 1 χd (1 / ((P.m:ℝ) + P.β)) 1 hcq0 le_rfl le_rfl (by positivity) hχd0 hχdN
      rfl zero_le_one (by rw [one_mul, mul_one]; exact hl1) P.detSampler hn
    rw [one_pow, mul_one] at hb
    have hb' : ((P.machine P.detSampler).toBatchAlg.numQueries : ℝ) ≤
        Cd * (1 / P.ε) ^ (s * χd) * l ^ (3 * N + 2) := hb
    have hX : 0 ≤ (1 / P.ε) ^ (s * χd) * l ^ (3 * N + 2) := by positivity
    refine hb'.trans ?_
    calc Cd * (1 / P.ε) ^ (s * χd) * l ^ (3 * N + 2)
        = Cd * ((1 / P.ε) ^ (s * χd) * l ^ (3 * N + 2)) := by ring
      _ ≤ (cT + Cd + Cr) * ((1 / P.ε) ^ (s * χd) * l ^ (3 * N + 2)) :=
          mul_le_mul_of_nonneg_right (by linarith) hX
      _ = _ := by ring
  · intro hr hρ0 hρ1
    have hlρ0 : 0 ≤ Real.log (1 / P.ρ) := Real.log_nonneg (by rw [le_div_iff₀ hρ0]; linarith)
    set lρ := 1 + Real.log (1 / P.ρ) with hlρ
    have hlρ1 : 1 ≤ lρ := by linarith
    have hΛ := hWP hρ0 hρ1
    set Λb := cW * l * lρ with hΛb
    have hΛb0 : 0 ≤ Λb := by positivity
    set W := 1 + Real.sqrt (2 * Λb) with hWdef
    have hW1 : 1 ≤ W := by have := Real.sqrt_nonneg (2 * Λb); linarith
    have hWle : W ≤ (2 + 2 * cW) * l * lρ := by
      have h1 := algcost_sqrt_le (2 * Λb) (by positivity)
      have h2 : 1 ≤ l * lρ := one_le_mul_of_one_le_of_one_le hl1 hlρ1
      have : (2 + 2 * cW) * l * lρ = 2 * (l * lρ) + 2 * Λb := by rw [hΛb]; ring
      rw [this]; linarith
    have hn : ∀ t ℓ, (P.nsub t ℓ : ℝ) ≤ 2 + (algcost_D P cbR W nJ / ((2:ℝ) ^ ℓ) ^ P.ν) ^
        (1 / ((P.m:ℝ) + P.β + 1 / 2)) := by
      intro t ℓ
      obtain ⟨-, -, hMD⟩ := algcost_D_props P hβ0 hL hε0 hr0 cbR W hcbR0 hW1 nJ hJt
      have hM0 := algcost_Mg_nonneg P hL hr0 t ℓ
      have hxi := algcost_xi_pos P hε0 hr0 t
      have h1 := algcost_nsub_rand P hr hβ0 t ℓ hxi hM0 Λb hΛb0 hΛ
      refine h1.trans ?_
      have hκ0 : (0:ℝ) ≤ 1 / ((P.m:ℝ) + P.β + 1 / 2) := by positivity
      refine add_le_add le_rfl ?_
      apply Real.rpow_le_rpow (by positivity) _ hκ0
      · refine le_trans ?_ (hMD t ℓ)
        have hs0 := Real.sqrt_nonneg (2 * Λb)
        have : algcost_cb P.m + (1 + lagC P.m) / (P.m.factorial : ℝ) * Real.sqrt (2 * Λb) ≤
            cbR * W := by
          have e1 : cbR * W = algcost_cb P.m + cq * Real.sqrt (2 * Λb) +
              (algcost_cb P.m * Real.sqrt (2 * Λb) + cq) := by rw [hcbR, hWdef]; ring
          have e2 : (1 + lagC P.m) / (P.m.factorial : ℝ) = cq := rfl
          rw [e1, e2]
          have := mul_nonneg hcb hs0
          linarith
        calc (algcost_cb P.m + (1 + lagC P.m) / (P.m.factorial : ℝ) * Real.sqrt (2 * Λb)) *
              (P.Mg t ℓ / P.xi t) ≤ (cbR * W) * (P.Mg t ℓ / P.xi t) :=
              mul_le_mul_of_nonneg_right this (by positivity)
          _ = _ := by ring
    have hb := hfin cbR W lρ χr (1 / ((P.m:ℝ) + P.β + 1 / 2)) (2 + 2 * cW) hcbR0 hW1 hlρ1
      (by positivity) hχr0 hχrN rfl (by positivity) hWle P.randSampler hn
    have hb' : ((P.machine P.randSampler).toBatchAlg.numQueries : ℝ) ≤
        Cr * (1 / P.ε) ^ (s * χr) * l ^ (3 * N + 2) * lρ ^ (3 * N + 2) := hb
    have hX : 0 ≤ (1 / P.ε) ^ (s * χr) * l ^ (3 * N + 2) * lρ ^ (3 * N + 2) := by positivity
    refine hb'.trans ?_
    calc Cr * (1 / P.ε) ^ (s * χr) * l ^ (3 * N + 2) * lρ ^ (3 * N + 2)
        = Cr * ((1 / P.ε) ^ (s * χr) * l ^ (3 * N + 2) * lρ ^ (3 * N + 2)) := by ring
      _ ≤ (cT + Cd + Cr) * ((1 / P.ε) ^ (s * χr) * l ^ (3 * N + 2) * lρ ^ (3 * N + 2)) :=
          mul_le_mul_of_nonneg_right (by linarith) hX
      _ = _ := by ring
lemma algcost_rpow_neg (ε a : ℝ) (hε : 0 < ε) : ε ^ (-a) = (1 / ε) ^ a := by
  rw [Real.rpow_neg hε.le, Real.div_rpow zero_le_one hε.le, Real.one_rpow, one_div]
lemma algcost_exps (d' m : ℕ) (β ν : ℝ) (hβ0 : 0 < β) (hν : ν = ((m + 1 : ℕ) : ℝ) + β) :
    max (((d' + 1 : ℕ) : ℝ) - 1) (ν / (ν - 1)) =
      ν * max ((d':ℝ) / ((m:ℝ) + 1 + β)) (1 / ((m:ℝ) + β)) ∧
    max (((d' + 1 : ℕ) : ℝ) - 1) (2 * ν / (2 * ν - 1)) =
      ν * max ((d':ℝ) / ((m:ℝ) + 1 + β)) (1 / ((m:ℝ) + β + 1 / 2)) ∧
    max ((((d' + 1 : ℕ) : ℝ) - 1) / ν) (1 / (ν - 1)) =
      1 * max ((d':ℝ) / ((m:ℝ) + 1 + β)) (1 / ((m:ℝ) + β)) ∧
    max ((((d' + 1 : ℕ) : ℝ) - 1) / ν) (2 / (2 * ν - 1)) =
      1 * max ((d':ℝ) / ((m:ℝ) + 1 + β)) (1 / ((m:ℝ) + β + 1 / 2)) := by
  have hνe : ν = (m:ℝ) + 1 + β := by rw [hν]; push_cast; ring
  have hν0 : 0 < ν := by rw [hνe]; positivity
  have h1 : ν - 1 = (m:ℝ) + β := by rw [hνe]; ring
  have h2 : 2 * ν - 1 = 2 * ((m:ℝ) + β + 1 / 2) := by rw [hνe]; ring
  have hd : ((d' + 1 : ℕ) : ℝ) - 1 = d' := by push_cast; ring
  have ha : 0 < (m:ℝ) + β := by positivity
  have hb : 0 < (m:ℝ) + β + 1 / 2 := by positivity
  rw [← hνe, hd]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1, mul_max_of_nonneg _ _ hν0.le]
    congr 1
    · field_simp
    · field_simp
  · rw [h2, mul_max_of_nonneg _ _ hν0.le]
    congr 1
    · field_simp
    · field_simp
  · rw [h1, one_mul]
  · rw [h2, one_mul]; congr 1; field_simp
theorem cost_bounds (d' m : ℕ) (hd' : 1 ≤ d') (β L Δ ν : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 ≤ L)
    (hΔ : 0 < Δ) (hν : ν = ((m + 1 : ℕ) : ℝ) + β) :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
      (∀ x0 : E (d' + 1), let P := parUnc d' m β L Δ ε (1 / 2) false x0;
        ((P.machine P.detSampler).toBatchAlg.numQueries : ℝ) ≤
          C * ε ^ (-(max (((d' + 1 : ℕ) : ℝ) - 1) (ν / (ν - 1)))) * (1 + Real.log (1 / ε)) ^ k ∧
        ((P.machine P.detSampler).toBatchAlg.rounds : ℝ) ≤ C * (1 + Real.log (1 / ε))) ∧
      (∀ (x0 : E (d' + 1)) (ρ : ℝ), 0 < ρ → ρ < 1 → let P := parUnc d' m β L Δ ε ρ true x0;
        ((P.machine P.randSampler).toBatchAlg.numQueries : ℝ) ≤
          C * ε ^ (-(max (((d' + 1 : ℕ) : ℝ) - 1) (2 * ν / (2 * ν - 1)))) * (1 + Real.log (1 / ε)) ^ k *
            (1 + Real.log (1 / ρ)) ^ k ∧
        ((P.machine P.randSampler).toBatchAlg.rounds : ℝ) ≤ C * (1 + Real.log (1 / ε))) ∧
      (let P := parCube d' m β L ε (1 / 2) false;
        ((P.machine P.detSampler).toBatchAlg.numQueries : ℝ) ≤
          C * ε ^ (-(max ((((d' + 1 : ℕ) : ℝ) - 1) / ν) (1 / (ν - 1)))) * (1 + Real.log (1 / ε)) ^ k ∧
        ((P.machine P.detSampler).toBatchAlg.rounds : ℝ) ≤ C * (1 + Real.log (1 / ε))) ∧
      (∀ ρ : ℝ, 0 < ρ → ρ < 1 → let P := parCube d' m β L ε ρ true;
        ((P.machine P.randSampler).toBatchAlg.numQueries : ℝ) ≤
          C * ε ^ (-(max ((((d' + 1 : ℕ) : ℝ) - 1) / ν) (2 / (2 * ν - 1)))) *
            (1 + Real.log (1 / ε)) ^ k * (1 + Real.log (1 / ρ)) ^ k ∧
        ((P.machine P.randSampler).toBatchAlg.rounds : ℝ) ≤ C * (1 + Real.log (1 / ε))) := by
  have hνe : ν = (m:ℝ) + 1 + β := by rw [hν]; push_cast; ring
  have hν0 : 0 < ν := by rw [hνe]; positivity
  obtain ⟨eA, eB, eC, eD⟩ := algcost_exps d' m β ν hβ0 hν
  set cG1 := L * (16 * Δ) ^ ((m:ℝ) + β) with hcG1
  obtain ⟨C1, k1, hC1, H1⟩ := algcost_general d' m β cG1 ν hβ0 (by positivity) hν0.le
  obtain ⟨C2, k2, hC2, H2⟩ := algcost_general d' m β L 1 hβ0 hL zero_le_one
  refine ⟨C1 + C2, k1 + k2, by positivity, fun ε hε0 hε1 => ?_⟩
  have hl1 := algcost_one_le_L ε hε0 hε1
  set l := 1 + Real.log (1 / ε) with hl
  have hu : 0 < 1 / ε := by positivity
  have hk1 : l ^ k1 ≤ l ^ (k1 + k2) := pow_le_pow_right₀ hl1 (by omega)
  have hk2 : l ^ k2 ≤ l ^ (k1 + k2) := pow_le_pow_right₀ hl1 (by omega)
  have hC1' : C1 ≤ C1 + C2 := by linarith
  have hC2' : C2 ≤ C1 + C2 := by linarith
  have hGunc : ∀ (ρ : ℝ) (rand : Bool) (x0 : E (d' + 1)),
      algcostH d' m β cG1 ν (parUnc d' m β L Δ ε ρ rand x0) := by
    intro ρ rand x0
    refine ⟨rfl, rfl, rfl, hL, hε0, hε1, (by show 0 < 16 * Δ / ε; positivity), ?_⟩
    show L * (16 * Δ / ε) ^ ((m:ℝ) + β) / ε ≤ cG1 * (1 / ε) ^ ν
    apply le_of_eq
    rw [hcG1, hνe, show (m:ℝ) + 1 + β = ((m:ℝ) + β) + 1 by ring, Real.rpow_add_one hu.ne',
      div_eq_mul_one_div (16 * Δ), Real.mul_rpow (by positivity) hu.le]
    ring
  have hGcube : ∀ (ρ : ℝ) (rand : Bool), algcostH d' m β L 1 (parCube d' m β L ε ρ rand) := by
    intro ρ rand
    refine ⟨rfl, rfl, rfl, hL, hε0, hε1, (by show (0:ℝ) < 1; norm_num), ?_⟩
    show L * (1:ℝ) ^ ((m:ℝ) + β) / ε ≤ L * (1 / ε) ^ (1:ℝ)
    rw [Real.one_rpow, Real.rpow_one]; apply le_of_eq; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x0
    obtain ⟨hR, hD, -⟩ := H1 _ (hGunc (1 / 2) false x0)
    have hD' : (((parUnc d' m β L Δ ε (1 / 2) false x0).machine
        (parUnc d' m β L Δ ε (1 / 2) false x0).detSampler).toBatchAlg.numQueries : ℝ) ≤
        C1 * (1 / ε) ^ (ν * max ((d':ℝ) / ((m:ℝ) + 1 + β)) (1 / ((m:ℝ) + β))) * l ^ k1 := hD rfl
    have hR' : (((parUnc d' m β L Δ ε (1 / 2) false x0).T : ℝ) + 1) ≤ C1 * l := hR
    refine ⟨?_, ?_⟩
    · rw [eA, algcost_rpow_neg _ _ hε0]
      refine hD'.trans ?_
      gcongr
    · rw [Machine.rounds_eq]
      refine le_trans (by exact_mod_cast hR') ?_
      gcongr
  · intro x0 ρ hρ0 hρ1
    obtain ⟨hR, -, hD⟩ := H1 _ (hGunc ρ true x0)
    have hlρ : 1 ≤ 1 + Real.log (1 / ρ) := algcost_one_le_L ρ hρ0 hρ1
    have hρk : (1 + Real.log (1 / ρ)) ^ k1 ≤ (1 + Real.log (1 / ρ)) ^ (k1 + k2) :=
      pow_le_pow_right₀ hlρ (by omega)
    have hD' : (((parUnc d' m β L Δ ε ρ true x0).machine
        (parUnc d' m β L Δ ε ρ true x0).randSampler).toBatchAlg.numQueries : ℝ) ≤
        C1 * (1 / ε) ^ (ν * max ((d':ℝ) / ((m:ℝ) + 1 + β)) (1 / ((m:ℝ) + β + 1 / 2))) * l ^ k1 *
          (1 + Real.log (1 / ρ)) ^ k1 := hD rfl hρ0 hρ1
    have hR' : (((parUnc d' m β L Δ ε ρ true x0).T : ℝ) + 1) ≤ C1 * l := hR
    refine ⟨?_, ?_⟩
    · rw [eB, algcost_rpow_neg _ _ hε0]
      refine hD'.trans ?_
      gcongr
    · rw [Machine.rounds_eq]
      refine le_trans (by exact_mod_cast hR') ?_
      gcongr
  · obtain ⟨hR, hD, -⟩ := H2 _ (hGcube (1 / 2) false)
    have hD' : (((parCube d' m β L ε (1 / 2) false).machine
        (parCube d' m β L ε (1 / 2) false).detSampler).toBatchAlg.numQueries : ℝ) ≤
        C2 * (1 / ε) ^ (1 * max ((d':ℝ) / ((m:ℝ) + 1 + β)) (1 / ((m:ℝ) + β))) * l ^ k2 := hD rfl
    have hR' : (((parCube d' m β L ε (1 / 2) false).T : ℝ) + 1) ≤ C2 * l := hR
    refine ⟨?_, ?_⟩
    · rw [eC, algcost_rpow_neg _ _ hε0]
      refine hD'.trans ?_
      gcongr
    · rw [Machine.rounds_eq]
      refine le_trans (by exact_mod_cast hR') ?_
      gcongr
  · intro ρ hρ0 hρ1
    obtain ⟨hR, -, hD⟩ := H2 _ (hGcube ρ true)
    have hlρ : 1 ≤ 1 + Real.log (1 / ρ) := algcost_one_le_L ρ hρ0 hρ1
    have hρk : (1 + Real.log (1 / ρ)) ^ k2 ≤ (1 + Real.log (1 / ρ)) ^ (k1 + k2) :=
      pow_le_pow_right₀ hlρ (by omega)
    have hD' : (((parCube d' m β L ε ρ true).machine
        (parCube d' m β L ε ρ true).randSampler).toBatchAlg.numQueries : ℝ) ≤
        C2 * (1 / ε) ^ (1 * max ((d':ℝ) / ((m:ℝ) + 1 + β)) (1 / ((m:ℝ) + β + 1 / 2))) * l ^ k2 *
          (1 + Real.log (1 / ρ)) ^ k2 := hD rfl hρ0 hρ1
    have hR' : (((parCube d' m β L ε ρ true).T : ℝ) + 1) ≤ C2 * l := hR
    refine ⟨?_, ?_⟩
    · rw [eD, algcost_rpow_neg _ _ hε0]
      refine hD'.trans ?_
      gcongr
    · rw [Machine.rounds_eq]
      refine le_trans (by exact_mod_cast hR') ?_
      gcongr
end HT
namespace HT
open Finset
theorem seed_nonempty (P : Par) : Nonempty P.Seed := by
  refine ⟨fun c i => ⟨0, ?_⟩⟩
  unfold Par.Kg
  exact Nat.pow_pos (Par.nsub_pos (P := P) _ _)
theorem valid_unc (d' m : ℕ) (β L Δ ε ρ : ℝ) (rand : Bool) (x0 : E (d' + 1)) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hL : 0 ≤ L) (hΔ : 0 < Δ) (hε : 0 < ε) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (parUnc d' m β L Δ ε ρ rand x0).Valid :=
  ⟨hβ0, hβ1, hL, hε, by show 0 < 16 * Δ / ε; positivity, hρ0, hρ1⟩
theorem valid_cube (d' m : ℕ) (β L ε ρ : ℝ) (rand : Bool) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hL : 0 ≤ L) (hε : 0 < ε) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (parCube d' m β L ε ρ rand).Valid :=
  ⟨hβ0, hβ1, hL, hε, by show (0 : ℝ) < 1; norm_num, hρ0, hρ1⟩
theorem wf_unc (d' m : ℕ) (β L Δ ε ρ : ℝ) (rand : Bool) (x0 : E (d' + 1)) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hL : 0 ≤ L) (hΔ : 0 < Δ) (hε : 0 < ε) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (parUnc d' m β L Δ ε ρ rand x0).WF 0 (parUnc d' m β L Δ ε ρ rand x0).init := by
  apply Par.wf_init (valid_unc d' m β L Δ ε ρ rand x0 hβ0 hβ1 hL hΔ hε hρ0 hρ1)
  · intro i
    have h : 0 < 16 * Δ / ε := by positivity
    show x0 i - 16 * Δ / ε / 2 ≤ x0 i ∧ x0 i ≤ x0 i - 16 * Δ / ε / 2 + 16 * Δ / ε
    constructor <;> linarith
  · intro h; exact absurd h (by simp [parUnc])
theorem wf_cube (d' m : ℕ) (β L ε ρ : ℝ) (rand : Bool) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hL : 0 ≤ L) (hε : 0 < ε) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (parCube d' m β L ε ρ rand).WF 0 (parCube d' m β L ε ρ rand).init := by
  apply Par.wf_init (valid_cube d' m β L ε ρ rand hβ0 hβ1 hL hε hρ0 hρ1)
  · intro i
    change (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0 + 1
    norm_num
  · intro _ i
    show (0 : ℝ) ≤ 0 ∧ (0 : ℝ) + 1 ≤ 1
    norm_num
open Classical in
theorem count_to_T {Ω : Type} [Fintype Ω] [Nonempty Ω] (ρ : ℝ) (Q : Ω → Prop) (G : Set Ω)
    (hG : (1 - ρ) * (Fintype.card Ω : ℝ) ≤ ((univ.filter (fun ω => ω ∈ G)).card : ℝ))
    (hQ : ∀ ω ∈ G, Q ω) :
    letI : MeasurableSpace Ω := ⊤
    ∃ T : Set Ω, MeasurableSet T ∧ 1 - ρ ≤ (PMF.uniformOfFintype Ω).toMeasure.real T ∧
      ∀ ω ∈ T, Q ω := by
  letI : MeasurableSpace Ω := ⊤
  haveI : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
  refine ⟨G, trivial, ?_, hQ⟩
  rw [unif_real]
  have hc : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  rw [le_div_iff₀ hc]
  convert hG using 2
open HOTrap in
theorem main_4_1 (d p : ℕ) (hd : 2 ≤ d) (hp : 1 ≤ p) (β L Δ ν : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hL : 0 ≤ L) (hΔ : 0 < Δ) (hν : ν = (p : ℝ) + β) :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
      (∀ x₀ : EuclideanSpace ℝ (Fin d), ∃ A : BatchAlg d Unit,
        (A.numQueries : ℝ) ≤
          C * ε ^ (-(max ((d : ℝ) - 1) (ν / (ν - 1)))) * (1 + Real.log (1 / ε)) ^ k ∧
        (A.rounds : ℝ) ≤ C * (1 + Real.log (1 / ε)) ∧
        ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, HolderClass p β L f → (∀ y, f x₀ - f y ≤ Δ) →
          ‖gradient f (A.run (gradient f) ())‖ ≤ ε) ∧
      (∀ (x₀ : EuclideanSpace ℝ (Fin d)) (ρ : ℝ), 0 < ρ → ρ < 1 →
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : MeasureTheory.Measure Ω)
          (_ : MeasureTheory.IsProbabilityMeasure P) (A : BatchAlg d Ω),
          (A.numQueries : ℝ) ≤
            C * ε ^ (-(max ((d : ℝ) - 1) (2 * ν / (2 * ν - 1)))) * (1 + Real.log (1 / ε)) ^ k *
              (1 + Real.log (1 / ρ)) ^ k ∧
          (A.rounds : ℝ) ≤ C * (1 + Real.log (1 / ε)) ∧
          ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, HolderClass p β L f → (∀ y, f x₀ - f y ≤ Δ) →
            ∃ T : Set Ω, MeasurableSet T ∧ 1 - ρ ≤ P.real T ∧
              ∀ ω ∈ T, ‖gradient f (A.run (gradient f) ω)‖ ≤ ε) ∧
      (∃ A : BatchAlg d Unit,
        (A.numQueries : ℝ) ≤
          C * ε ^ (-(max (((d : ℝ) - 1) / ν) (1 / (ν - 1)))) * (1 + Real.log (1 / ε)) ^ k ∧
        (A.rounds : ℝ) ≤ C * (1 + Real.log (1 / ε)) ∧
        ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, HolderClass p β L f →
          A.run (gradient f) () ∈ GeomDRSub.cube d ∧
            ∀ γ : ℝ, 0 < γ → ‖projGrad f γ (A.run (gradient f) ())‖ ≤ ε) ∧
      (∀ ρ : ℝ, 0 < ρ → ρ < 1 →
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : MeasureTheory.Measure Ω)
          (_ : MeasureTheory.IsProbabilityMeasure P) (A : BatchAlg d Ω),
          (A.numQueries : ℝ) ≤
            C * ε ^ (-(max (((d : ℝ) - 1) / ν) (2 / (2 * ν - 1)))) * (1 + Real.log (1 / ε)) ^ k *
              (1 + Real.log (1 / ρ)) ^ k ∧
          (A.rounds : ℝ) ≤ C * (1 + Real.log (1 / ε)) ∧
          ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, HolderClass p β L f →
            ∃ T : Set Ω, MeasurableSet T ∧ 1 - ρ ≤ P.real T ∧
              ∀ ω ∈ T, A.run (gradient f) ω ∈ GeomDRSub.cube d ∧
                ∀ γ : ℝ, 0 < γ → ‖projGrad f γ (A.run (gradient f) ω)‖ ≤ ε) := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  obtain ⟨C, k, hC, hcost⟩ := cost_bounds d' m (by omega) β L Δ ν hβ0 hβ1 hL hΔ hν
  refine ⟨C, k, hC, fun ε hε0 hε1 => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hcost ε hε0 hε1
  refine ⟨fun x0 => ?_, fun x0 ρ hρ0 hρ1 => ?_, ?_, fun ρ hρ0 hρ1 => ?_⟩
  · obtain ⟨hq, hr⟩ := h1 x0
    refine ⟨((parUnc d' m β L Δ ε (1 / 2) false x0).machine
      (parUnc d' m β L Δ ε (1 / 2) false x0).detSampler).toBatchAlg, hq, hr, fun f hf hgap => ?_⟩
    have hV := valid_unc d' m β L Δ ε (1 / 2) false x0 hβ0 hβ1 hL hΔ hε0 (by norm_num) (by norm_num)
    exact (Par.run_det hV rfl f hf (wf_unc d' m β L Δ ε (1 / 2) false x0 hβ0 hβ1 hL hΔ hε0
      (by norm_num) (by norm_num))
      (Par.inv_init_unc hV rfl f Δ hΔ hgap rfl (fun _ => rfl))).1 rfl
  · obtain ⟨hq, hr⟩ := h2 x0 ρ hρ0 hρ1
    haveI := seed_nonempty (parUnc d' m β L Δ ε ρ true x0)
    letI : MeasurableSpace (parUnc d' m β L Δ ε ρ true x0).Seed := ⊤
    refine ⟨(parUnc d' m β L Δ ε ρ true x0).Seed, ⊤,
      (PMF.uniformOfFintype (parUnc d' m β L Δ ε ρ true x0).Seed).toMeasure, inferInstance,
      ((parUnc d' m β L Δ ε ρ true x0).machine (parUnc d' m β L Δ ε ρ true x0).randSampler).toBatchAlg,
      hq, hr, fun f hf hgap => ?_⟩
    have hV := valid_unc d' m β L Δ ε ρ true x0 hβ0 hβ1 hL hΔ hε0 hρ0 hρ1
    obtain ⟨G, hG, hQ⟩ := Par.run_rand hV rfl f hf
      (wf_unc d' m β L Δ ε ρ true x0 hβ0 hβ1 hL hΔ hε0 hρ0 hρ1)
      (Par.inv_init_unc hV rfl f Δ hΔ hgap rfl (fun _ => rfl))
    obtain ⟨T, hT1, hT2, hT3⟩ := count_to_T ρ _ G hG hQ
    exact ⟨T, hT1, hT2, fun ω hω => (hT3 ω hω).1 rfl⟩
  · obtain ⟨hq, hr⟩ := h3
    refine ⟨((parCube d' m β L ε (1 / 2) false).machine
      (parCube d' m β L ε (1 / 2) false).detSampler).toBatchAlg, hq, hr, fun f hf => ?_⟩
    have hV := valid_cube d' m β L ε (1 / 2) false hβ0 hβ1 hL hε0 (by norm_num) (by norm_num)
    exact (Par.run_det hV rfl f hf (wf_cube d' m β L ε (1 / 2) false hβ0 hβ1 hL hε0
      (by norm_num) (by norm_num))
      (Par.inv_init_cube (P := parCube d' m β L ε (1 / 2) false) rfl (fun _ => rfl) rfl f)).2 rfl
  · obtain ⟨hq, hr⟩ := h4 ρ hρ0 hρ1
    haveI := seed_nonempty (parCube d' m β L ε ρ true)
    letI : MeasurableSpace (parCube d' m β L ε ρ true).Seed := ⊤
    refine ⟨(parCube d' m β L ε ρ true).Seed, ⊤,
      (PMF.uniformOfFintype (parCube d' m β L ε ρ true).Seed).toMeasure, inferInstance,
      ((parCube d' m β L ε ρ true).machine (parCube d' m β L ε ρ true).randSampler).toBatchAlg,
      hq, hr, fun f hf => ?_⟩
    have hV := valid_cube d' m β L ε ρ true hβ0 hβ1 hL hε0 hρ0 hρ1
    obtain ⟨G, hG, hQ⟩ := Par.run_rand hV rfl f hf
      (wf_cube d' m β L ε ρ true hβ0 hβ1 hL hε0 hρ0 hρ1)
      (Par.inv_init_cube (P := parCube d' m β L ε ρ true) rfl (fun _ => rfl) rfl f)
    obtain ⟨T, hT1, hT2, hT3⟩ := count_to_T ρ _ G hG hQ
    exact ⟨T, hT1, hT2, fun ω hω => (hT3 ω hω).2 rfl⟩
end HT
open HOTrap in
theorem solution (d p : ℕ) (hd : 2 ≤ d) (hp : 1 ≤ p) (β L Δ ν : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hL : 0 ≤ L) (hΔ : 0 < Δ) (hν : ν = (p : ℝ) + β) :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
      (∀ x₀ : EuclideanSpace ℝ (Fin d), ∃ A : BatchAlg d Unit,
        (A.numQueries : ℝ) ≤
          C * ε ^ (-(max ((d : ℝ) - 1) (ν / (ν - 1)))) * (1 + Real.log (1 / ε)) ^ k ∧
        (A.rounds : ℝ) ≤ C * (1 + Real.log (1 / ε)) ∧
        ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, HolderClass p β L f → (∀ y, f x₀ - f y ≤ Δ) →
          ‖gradient f (A.run (gradient f) ())‖ ≤ ε) ∧
      (∀ (x₀ : EuclideanSpace ℝ (Fin d)) (ρ : ℝ), 0 < ρ → ρ < 1 →
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : MeasureTheory.Measure Ω)
          (_ : MeasureTheory.IsProbabilityMeasure P) (A : BatchAlg d Ω),
          (A.numQueries : ℝ) ≤
            C * ε ^ (-(max ((d : ℝ) - 1) (2 * ν / (2 * ν - 1)))) * (1 + Real.log (1 / ε)) ^ k *
              (1 + Real.log (1 / ρ)) ^ k ∧
          (A.rounds : ℝ) ≤ C * (1 + Real.log (1 / ε)) ∧
          ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, HolderClass p β L f → (∀ y, f x₀ - f y ≤ Δ) →
            ∃ T : Set Ω, MeasurableSet T ∧ 1 - ρ ≤ P.real T ∧
              ∀ ω ∈ T, ‖gradient f (A.run (gradient f) ω)‖ ≤ ε) ∧
      (∃ A : BatchAlg d Unit,
        (A.numQueries : ℝ) ≤
          C * ε ^ (-(max (((d : ℝ) - 1) / ν) (1 / (ν - 1)))) * (1 + Real.log (1 / ε)) ^ k ∧
        (A.rounds : ℝ) ≤ C * (1 + Real.log (1 / ε)) ∧
        ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, HolderClass p β L f →
          A.run (gradient f) () ∈ GeomDRSub.cube d ∧
            ∀ γ : ℝ, 0 < γ → ‖projGrad f γ (A.run (gradient f) ())‖ ≤ ε) ∧
      (∀ ρ : ℝ, 0 < ρ → ρ < 1 →
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : MeasureTheory.Measure Ω)
          (_ : MeasureTheory.IsProbabilityMeasure P) (A : BatchAlg d Ω),
          (A.numQueries : ℝ) ≤
            C * ε ^ (-(max (((d : ℝ) - 1) / ν) (2 / (2 * ν - 1)))) * (1 + Real.log (1 / ε)) ^ k *
              (1 + Real.log (1 / ρ)) ^ k ∧
          (A.rounds : ℝ) ≤ C * (1 + Real.log (1 / ε)) ∧
          ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, HolderClass p β L f →
            ∃ T : Set Ω, MeasurableSet T ∧ 1 - ρ ≤ P.real T ∧
              ∀ ω ∈ T, A.run (gradient f) ω ∈ GeomDRSub.cube d ∧
                ∀ γ : ℝ, 0 < γ → ‖projGrad f γ (A.run (gradient f) ω)‖ ≤ ε) :=
  HT.main_4_1 d p hd hp β L Δ ν hβ0 hβ1 hL hΔ hν
