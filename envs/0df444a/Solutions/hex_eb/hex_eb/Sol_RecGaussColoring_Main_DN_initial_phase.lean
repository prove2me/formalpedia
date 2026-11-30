-- Prove2me | solution 1 for RecGaussColoring.Main.DN.initial_phase
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:02:15.729809+00:00
-- url     : https://prove2.me/submissions/1888b3f6-0626-4720-bd45-98860a2a62f5

import Theorems.hex_08.hex_0c.Thm_RecGaussColoring_Main_DN_blum_good_triple
import Theorems.hex_3b.hex_f8.Thm_RecGaussColoring_Main_DN_approx_is_spec
import Theorems.hex_1d.hex_93.Thm_RecGaussColoring_Main_DN_regularize_spec

open scoped Classical
open Filter Asymptotics
noncomputable section

namespace RecGaussColoring.Main.DN6I

open RecGaussColoring.Main RecGaussColoring.Main.DN

lemma log_pow_le (k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n → (Real.log ((n:ℝ) + 2)) ^ k ≤ K * (n:ℝ) ^ δ := by
  have h1 : (fun x : ℝ => Real.log x ^ k) =o[atTop] (fun x => x ^ δ) :=
    isLittleO_log_rpow_rpow_atTop (k : ℝ) hδ |>.congr_left (fun x => by
      simp [Real.rpow_natCast])
  have h2 : (fun x : ℝ => Real.log (x + 2) ^ k) =o[atTop] (fun x => (x+2) ^ δ) :=
    h1.comp_tendsto (tendsto_atTop_add_const_right _ 2 tendsto_id)
  have h3 : (fun x : ℝ => (x + 2) ^ δ) =O[atTop] (fun x => x ^ δ) := by
    apply Asymptotics.IsBigO.of_bound (3 ^ δ)
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    calc (x + 2) ^ δ ≤ (3 * x) ^ δ := Real.rpow_le_rpow (by linarith) (by linarith) hδ.le
      _ = 3 ^ δ * x ^ δ := Real.mul_rpow (by norm_num) (by linarith)
  have h4 := (h2.trans_isBigO h3).bound one_pos
  obtain ⟨N, hN⟩ := eventually_atTop.1 h4
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ n : ℕ, n ≤ ⌈N⌉₊ → (Real.log ((n:ℝ) + 2)) ^ k ≤ M :=
    ⟨∑ n ∈ Finset.range (⌈N⌉₊ + 1), |Real.log ((n:ℝ) + 2) ^ k|, fun n hn => by
      have : n ∈ Finset.range (⌈N⌉₊ + 1) := Finset.mem_range.2 (by omega)
      exact (le_abs_self _).trans (Finset.single_le_sum (f := fun n : ℕ => |Real.log ((n:ℝ) + 2) ^ k|)
        (fun _ _ => abs_nonneg _) this)⟩
  refine ⟨max M 1 + 1, by positivity, fun n hn => ?_⟩
  have hn1 : (1:ℝ) ≤ (n:ℝ) ^ δ := Real.one_le_rpow (by exact_mod_cast hn) hδ.le
  by_cases hnN : n ≤ ⌈N⌉₊
  · calc _ ≤ M := hM n hnN
      _ ≤ (max M 1 + 1) * 1 := by linarith [le_max_left M 1]
      _ ≤ _ := by gcongr
  · have hx : N ≤ (n:ℝ) := by
      have := Nat.lt_of_not_le hnN
      exact (Nat.le_ceil N).trans (by exact_mod_cast this.le)
    have := hN n hx
    have hl : 0 ≤ Real.log ((n:ℝ)+2) ^ k := pow_nonneg (Real.log_nonneg (by linarith)) _
    simp only [Real.norm_eq_abs, abs_of_nonneg hl,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) δ)] at this
    calc _ ≤ 1 * (n:ℝ) ^ δ := this
      _ ≤ _ := by gcongr; linarith [le_max_right M 1]

/-- `A · log(n+2)^4 ≤ n^ζ` for all large `n`. -/
lemma ev_log4 (ζ : ℝ) (hζ : 0 < ζ) (A : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → A * Real.log ((n : ℝ) + 2) ^ 4 ≤ (n : ℝ) ^ ζ := by
  obtain ⟨K, hK, hKb⟩ := log_pow_le 4 (ζ / 2) (by positivity)
  have ht := ((tendsto_rpow_atTop (by positivity : 0 < ζ / 2)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (|A| * K))
  obtain ⟨N, hN⟩ := eventually_atTop.1 ht
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have h1 := hKb n hn1
  have h2 : |A| * K ≤ (n : ℝ) ^ (ζ / 2) := hN n (le_of_max_le_left hn)
  have hl : 0 ≤ Real.log ((n : ℝ) + 2) ^ 4 := by positivity
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc A * Real.log ((n : ℝ) + 2) ^ 4 ≤ |A| * Real.log ((n : ℝ) + 2) ^ 4 :=
        mul_le_mul_of_nonneg_right (le_abs_self A) hl
    _ ≤ |A| * (K * (n : ℝ) ^ (ζ / 2)) := mul_le_mul_of_nonneg_left h1 (abs_nonneg A)
    _ = (|A| * K) * (n : ℝ) ^ (ζ / 2) := by ring
    _ ≤ (n : ℝ) ^ (ζ / 2) * (n : ℝ) ^ (ζ / 2) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (n : ℝ) ^ ζ := by rw [← Real.rpow_add' hn0 (by positivity)]; ring_nf

lemma one_le_log (n : ℕ) (hn : 1 ≤ n) : 1 ≤ Real.log ((n : ℝ) + 2) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

end RecGaussColoring.Main.DN6I

open RecGaussColoring.Main RecGaussColoring.Main.DN RecGaussColoring.Main.DN6I in
theorem solution (ζ : ℝ) (hζ : 0 < ζ) (l m : ℕ) (hm : 20 * (2 * l + 1) ≤ m) :
    ∃ n₀ : ℕ, ∀ (P : Prm) (I : Graph3), P.lIS = l → P.binM = m → n₀ ≤ I.n → ThreeColorable I →
      GlobalOK P I → (I.n : ℝ) ^ (1 / 2 : ℝ) ≤ (minDeg I : ℝ) →
      ∃ x ∈ tripleList I P,
        (Independent I (approxIS I l (tripleSets I P x.1 x.2.1 x.2.2).2) ∧
          I.n ≤ P.kk I.n * (approxIS I l (tripleSets I P x.1 x.2.1 x.2.2).2).card) ∨
        (RoundCore I x.1
            (regularize I (tripleSets I P x.1 x.2.1 x.2.2).1 (tripleSets I P x.1 x.2.1 x.2.2).2).1
            (regularize I (tripleSets I P x.1 x.2.1 x.2.2).1 (tripleSets I P x.1 x.2.1 x.2.2).2).2.1
            (regularize I (tripleSets I P x.1 x.2.1 x.2.2).1 (tripleSets I P x.1 x.2.1 x.2.2).2).2.2
            ((minDeg I : ℝ) * (I.n : ℝ) ^ (-ζ)) ∧
          (minDeg I : ℝ) ^ 2 * (P.kk I.n : ℝ) * (I.n : ℝ) ^ (-ζ) / (I.n : ℝ) ^ (1 + 1 / ((l : ℝ) + 1)) ≤
            (((regularize I (tripleSets I P x.1 x.2.1 x.2.2).1
              (tripleSets I P x.1 x.2.1 x.2.2).2).2.2 : ℚ) : ℝ) ∧
          (((regularize I (tripleSets I P x.1 x.2.1 x.2.2).1
              (tripleSets I P x.1 x.2.1 x.2.2).2).2.1.card : ℕ) : ℝ) ≤
            (I.n : ℝ) ^ (1 + 1 / ((l : ℝ) + 1) + ζ) / (P.kk I.n : ℝ)) := by
  obtain ⟨c, hc, hblum⟩ := blum_good_triple m (by omega)
  have hlog43 : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  obtain ⟨N1, hN1⟩ := ev_log4 ζ hζ ((16 / 3) * ((l : ℝ) + 1))
  obtain ⟨N2, hN2⟩ := ev_log4 ζ hζ ((128 / 3) * ((l : ℝ) + 1) / c ^ 2)
  obtain ⟨N3, hN3⟩ := ev_log4 ζ hζ (12 * (1 / Real.log (4 / 3) + 2) / c)
  refine ⟨max (max N1 N2) (max N3 1), ?_⟩
  intro P I hlP hmP hn h3 hOK hdeg
  have hn1 : 1 ≤ I.n := le_trans (le_max_right _ _) (le_of_max_le_right hn)
  have hnr : (1 : ℝ) ≤ I.n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < I.n := by linarith
  have hd0r : (0 : ℝ) < (minDeg I : ℝ) := lt_of_lt_of_le (by positivity) hdeg
  have hd0 : 0 < minDeg I := by exact_mod_cast hd0r
  obtain ⟨x, hx, hS, hE, R, hRT, hRind, hR⟩ := hblum P I hmP h3 hd0
  refine ⟨x, hx, ?_⟩
  set S0 := (tripleSets I P x.1 x.2.1 x.2.2).1 with hS0
  set T0 := (tripleSets I P x.1 x.2.1 x.2.2).2 with hT0
  set A := approxIS I l T0 with hA
  set rg := regularize I S0 T0 with hrg
  set d : ℝ := (minDeg I : ℝ) with hd
  set ℓ : ℝ := Real.log ((I.n : ℝ) + 2) with hℓ
  set X : ℝ := (I.n : ℝ) ^ ζ with hX
  set lam : ℝ := 1 / ((l : ℝ) + 1) with hlam
  obtain ⟨hAsub, hAind, hAbound⟩ := approx_is_spec I l T0
  by_cases hbig : I.n ≤ P.kk I.n * A.card
  · exact Or.inl ⟨hAind, hbig⟩
  right
  have hsmall : (P.kk I.n : ℝ) * A.card ≤ I.n := by
    have : P.kk I.n * A.card < I.n := Nat.lt_of_not_le hbig
    exact_mod_cast this.le
  have hkk1 : 1 ≤ P.kk I.n := by
    rcases Nat.eq_zero_or_pos (P.kk I.n) with h0 | h0
    · have := hOK.2.1; rw [h0] at this; simp at this; omega
    · exact h0
  have hkk : (1 : ℝ) ≤ P.kk I.n := by exact_mod_cast hkk1
  have hℓ1 : 1 ≤ ℓ := one_le_log I.n hn1
  have hX0 : 0 < X := by positivity
  have hXinv : (I.n : ℝ) ^ (-ζ) = X⁻¹ := Real.rpow_neg hn0.le ζ
  -- asymptotic facts
  have hℓ4 : 1 ≤ ℓ ^ 4 := one_le_pow₀ hℓ1
  have hX1 : (16 / 3) * ((l : ℝ) + 1) ≤ X := by
    have := hN1 I.n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
    have h0 : 0 ≤ (16 / 3) * ((l : ℝ) + 1) := by positivity
    have := mul_le_mul_of_nonneg_left hℓ4 h0
    linarith
  have hX2 : (128 / 3) * ((l : ℝ) + 1) * ℓ ^ 4 ≤ c ^ 2 * X := by
    have := hN2 I.n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
    linarith
  have hX3 : 12 * (1 / Real.log (4 / 3) + 2) * ℓ ^ 4 ≤ c * X := by
    have := hN3 I.n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
    rw [div_mul_eq_mul_div, div_le_iff₀ hc] at this
    linarith
  -- sizes
  have hTn : (T0.card : ℝ) ≤ I.n := by
    have := Finset.card_le_univ T0; rw [Fintype.card_fin] at this; exact_mod_cast this
  have hlam0 : 0 ≤ lam := by positivity
  have hTpow : (T0.card : ℝ) ^ lam ≤ (I.n : ℝ) ^ lam :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hTn hlam0
  have hnlam : 1 ≤ (I.n : ℝ) ^ lam := Real.one_le_rpow hnr hlam0
  have hRbd := hAbound R hRT hRind
  have hm0 : (0 : ℝ) < m := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hu : (2 * (l : ℝ) + 1) * (5 / (m : ℝ)) ≤ 1 / 4 := by
    rw [mul_div_assoc', div_le_iff₀ hm0]
    have : (20 * (2 * (l : ℝ) + 1)) ≤ m := by exact_mod_cast hm
    linarith
  have hT0nn : (0 : ℝ) ≤ T0.card := Nat.cast_nonneg _
  have h38 : 3 / 8 * (T0.card : ℝ) ≤ (2 * (l : ℝ) + 1) * R.card - l * T0.card := by
    have e1 := mul_le_mul_of_nonneg_left hR (by positivity : (0 : ℝ) ≤ 2 * (l : ℝ) + 1)
    have e2 := mul_le_mul_of_nonneg_right hu hT0nn
    linarith
  have hA2 : 3 / 8 * (T0.card : ℝ) ≤ ((l : ℝ) + 1) * A.card * (2 * (I.n : ℝ) ^ lam) := by
    refine h38.trans (hRbd.trans ?_)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have hY : (I.n : ℝ) ^ (1 + lam) = I.n * (I.n : ℝ) ^ lam := by
    rw [Real.rpow_add hn0, Real.rpow_one]
  have hkT : (P.kk I.n : ℝ) * T0.card ≤ (16 / 3) * ((l : ℝ) + 1) * (I.n : ℝ) ^ (1 + lam) := by
    rw [hY]
    have := mul_le_mul_of_nonneg_left hA2 (by positivity : (0 : ℝ) ≤ P.kk I.n)
    have e : (P.kk I.n : ℝ) * (((l : ℝ) + 1) * A.card * (2 * (I.n : ℝ) ^ lam)) =
        2 * ((l : ℝ) + 1) * (I.n : ℝ) ^ lam * ((P.kk I.n : ℝ) * A.card) := by ring
    have h2 := mul_le_mul_of_nonneg_left hsmall
      (by positivity : (0 : ℝ) ≤ 2 * ((l : ℝ) + 1) * (I.n : ℝ) ^ lam)
    linarith
  -- edge count
  have hℓ0 : 0 < ℓ := by linarith
  have hS1 : c * d / ℓ ^ 2 ≤ S0.card := hS
  have hSpos : (0 : ℝ) < S0.card := lt_of_lt_of_le (by positivity) hS1
  have hEpos' : (0 : ℝ) < edgeCount I S0 T0 := lt_of_lt_of_le (by positivity) hE
  have hEpos : 0 < edgeCount I S0 T0 := by exact_mod_cast hEpos'
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := regularize_spec I S0 T0 hEpos
  have hT0pos : (0 : ℝ) < T0.card := by
    have := Finset.card_pos.2 (r4.mono r2); exact_mod_cast this
  have hE2 : c ^ 2 * d ^ 2 ≤ (edgeCount I S0 T0 : ℝ) * ℓ ^ 4 := by
    have a1 : c * S0.card * d ≤ (edgeCount I S0 T0 : ℝ) * ℓ ^ 2 := by
      rwa [div_le_iff₀ (by positivity)] at hE
    have a2 : c * d ≤ S0.card * ℓ ^ 2 := by rwa [div_le_iff₀ (by positivity)] at hS1
    have a3 := mul_le_mul_of_nonneg_left a2 (by positivity : (0 : ℝ) ≤ c * d)
    have a4 := mul_le_mul_of_nonneg_right a1 (by positivity : (0 : ℝ) ≤ ℓ ^ 2)
    linarith
  refine ⟨⟨r1.trans (Finset.filter_subset _ _), r3, r4, r5, ?_, ?_⟩, ?_, ?_⟩
  · -- degrees S → T at least d n^{-ζ}
    intro s hs
    refine le_trans ?_ (r8 s hs)
    have hlb : Real.logb (4 / 3) (I.n : ℝ) ≤ ℓ / Real.log (4 / 3) := by
      rw [Real.logb]
      exact div_le_div_of_nonneg_right (Real.log_le_log hn0 (by linarith)) hlog43.le
    have hlb0 : 0 ≤ Real.logb (4 / 3) (I.n : ℝ) := Real.logb_nonneg (by norm_num) hnr
    set B : ℝ := 12 * (Real.logb (4 / 3) (I.n : ℝ) + 2) with hB
    have hB0 : 0 < B := by positivity
    have key : B * ℓ ^ 2 ≤ c * X := by
      have hBℓ : B ≤ 12 * (1 / Real.log (4 / 3) + 2) * ℓ := by
        rw [hB]
        have : ℓ / Real.log (4 / 3) = 1 / Real.log (4 / 3) * ℓ := by ring
        linarith
      have hℓ2 : ℓ ^ 3 ≤ ℓ ^ 4 := pow_le_pow_right₀ hℓ1 (by norm_num)
      have hc0 : 0 ≤ 12 * (1 / Real.log (4 / 3) + 2) := by positivity
      calc B * ℓ ^ 2 ≤ 12 * (1 / Real.log (4 / 3) + 2) * ℓ * ℓ ^ 2 :=
            mul_le_mul_of_nonneg_right hBℓ (by positivity)
        _ = 12 * (1 / Real.log (4 / 3) + 2) * ℓ ^ 3 := by ring
        _ ≤ 12 * (1 / Real.log (4 / 3) + 2) * ℓ ^ 4 := mul_le_mul_of_nonneg_left hℓ2 hc0
        _ ≤ c * X := hX3
    rw [hXinv, le_div_iff₀ (by positivity)]
    clear_value S0 T0 A rg d ℓ X lam B
    have hXX : X⁻¹ * X = 1 := inv_mul_cancel₀ hX0.ne'
    have hne : X * ℓ ^ 2 ≠ 0 := by positivity
    calc d * X⁻¹ * (S0.card * B) = (d * S0.card) * (B * ℓ ^ 2) / (X * ℓ ^ 2) := by
          rw [eq_div_iff hne]; linear_combination (d * S0.card * B * ℓ ^ 2) * hXX
      _ ≤ (d * S0.card) * (c * X) / (X * ℓ ^ 2) := by gcongr
      _ = c * S0.card * d / ℓ ^ 2 := by
          rw [div_eq_div_iff hne (by positivity)]; ring
      _ ≤ _ := hE
  · intro t ht
    obtain ⟨a1, a2⟩ := r7 t ht
    exact ⟨by exact_mod_cast a1, by exact_mod_cast a2⟩
  · -- δ_r lower bound
    have h6 : (edgeCount I S0 T0 : ℝ) / (8 * T0.card) ≤ (rg.2.2 : ℝ) := by
      have : ((avgDeg I S0 T0 / 8 : ℚ) : ℝ) ≤ (rg.2.2 : ℝ) := by exact_mod_cast r6
      refine le_trans (le_of_eq ?_) this
      simp only [avgDeg]; push_cast; ring
    refine le_trans ?_ h6
    clear_value S0 T0 A rg d ℓ X lam
    have hYpos : (0 : ℝ) < (I.n : ℝ) ^ (1 + lam) := by positivity
    rw [hXinv, div_le_div_iff₀ hYpos (by positivity)]
    have hpos : 0 < X * ℓ ^ 4 := by positivity
    refine le_of_mul_le_mul_right ?_ hpos
    have e1 : d ^ 2 * (P.kk I.n : ℝ) * X⁻¹ * (8 * T0.card) * (X * ℓ ^ 4) =
        8 * d ^ 2 * ℓ ^ 4 * ((P.kk I.n : ℝ) * T0.card) := by
      have hXX : X⁻¹ * X = 1 := inv_mul_cancel₀ hX0.ne'
      linear_combination (8 * d ^ 2 * ℓ ^ 4 * ((P.kk I.n : ℝ) * T0.card)) * hXX
    rw [e1]
    have s1 := mul_le_mul_of_nonneg_left hkT (by positivity : (0 : ℝ) ≤ 8 * d ^ 2 * ℓ ^ 4)
    have s2 := mul_le_mul_of_nonneg_left hX2
      (by positivity : (0 : ℝ) ≤ d ^ 2 * (I.n : ℝ) ^ (1 + lam))
    have s3 := mul_le_mul_of_nonneg_right hE2 (by positivity : (0 : ℝ) ≤ X * (I.n : ℝ) ^ (1 + lam))
    linarith only [s1, s2, s3]
  · -- |T_r| bound
    have hTr : (rg.2.1.card : ℝ) ≤ T0.card := by exact_mod_cast Finset.card_le_card r2
    clear_value S0 T0 A rg d ℓ X lam
    rw [le_div_iff₀ (by positivity), Real.rpow_add hn0]
    have := mul_le_mul_of_nonneg_right hX1 (by positivity : (0 : ℝ) ≤ (I.n : ℝ) ^ (1 + lam))
    have h2 := mul_le_mul_of_nonneg_right hTr (by positivity : (0 : ℝ) ≤ P.kk I.n)
    rw [← hX]
    linarith only [this, h2, hkT]
