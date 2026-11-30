-- Prove2me | solution 1 for RandomIsetThreshold.Degree.theorem_1_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:02:22.441981+00:00
-- url     : https://prove2.me/submissions/a08288b0-b81a-4361-a10a-dc7712ab8f5e

import Mathlib
import Theorems.hex_67.hex_49.Thm_RandomIsetThreshold_Degree_claim_4_1
import Theorems.hex_3b.hex_43.Thm_RandomIsetThreshold_Degree_claim_4_7
import Theorems.hex_47.hex_14.Thm_RandomIsetThreshold_Degree_lemma_4_2
import Theorems.hex_df.hex_44.Thm_RandomIsetThreshold_Degree_lemma_4_3
import Theorems.hex_58.hex_47.Thm_RandomIsetThreshold_Degree_lemma_4_4
import Theorems.hex_36.hex_da.Thm_RandomIsetThreshold_Degree_lemma_4_5
open Filter Topology
namespace RandomIsetThreshold.Degree.T15
theorem key_root_bound (x P a : ℝ) (T K : ℕ) (hT : 1 ≤ T) (hx : 0 ≤ x) (ha : 0 ≤ a)
    (hxP : x ^ (2 * T) ≤ P) (hP : P ≤ 3 * (T : ℝ) ^ (4 * K) * Real.exp (-a)) :
    x ≤ 3 * Real.exp (2 * K) * Real.exp (-(a / (2 * T))) := by
  by_contra hcon
  push Not at hcon
  set y := 3 * Real.exp (2 * K) * Real.exp (-(a / (2 * T))) with hy
  have hy0 : 0 ≤ y := by positivity
  have h2T : 2 * T ≠ 0 := by omega
  have hlt : y ^ (2 * T) < x ^ (2 * T) := pow_lt_pow_left₀ hcon hy0 h2T
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hyT : y ^ (2 * T) = 3 ^ (2 * T) * Real.exp (4 * K * T) * Real.exp (-a) := by
    rw [hy, mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 2
    · push_cast; ring_nf
    · push_cast; field_simp
  have h3 : (3 : ℝ) ≤ 3 ^ (2 * T) := by
    calc (3 : ℝ) = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ (2 * T) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hTe : (T : ℝ) ^ (4 * K) ≤ Real.exp (4 * K * T) := by
    have h1 : (T : ℝ) ≤ Real.exp T := by
      have := Real.add_one_le_exp (T : ℝ); linarith
    calc (T : ℝ) ^ (4 * K) ≤ (Real.exp T) ^ (4 * K) := pow_le_pow_left₀ hTpos.le h1 _
      _ = Real.exp (4 * K * T) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have : 3 * (T : ℝ) ^ (4 * K) * Real.exp (-a) ≤ y ^ (2 * T) := by
    rw [hyT]
    have he := Real.exp_pos (-a)
    have hT4 : 0 ≤ (T : ℝ) ^ (4 * K) := by positivity
    gcongr
  linarith
theorem sq_le_max_add (s q : ℝ) : s ^ 2 ≤ max (s ^ 2 - q) 0 + q := by
  have := le_max_left (s ^ 2 - q) 0; linarith
theorem block_bound (p lb ℓ L Λ F τ : ℝ) (m r : ℕ) (hr : 2 ≤ r)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hlb : p ≤ lb) (hℓ : 0 < ℓ) (hL : 0 < L) (hF : 0 < F)
    (hLr : L ^ (r - 1) = F * ℓ / lb) (hΛ : 0 < Λ) (hτ : τ = Λ / (p * L ^ r)) (hτ2 : τ ≤ 1 / 2)
    (hm : (m : ℝ) ≤ (1 + lb) / τ + 1) : Λ / (4 * F) * m ≤ ℓ * L := by
  have hlb0 : 0 < lb := lt_of_lt_of_le hp0 hlb
  have hLr' : L ^ r = F * ℓ / lb * L := by
    rw [← hLr, ← pow_succ]; congr 1; omega
  have hτpos : 0 < τ := by rw [hτ]; positivity
  set X := (1 + lb) / τ with hX
  have hX2 : 2 ≤ X := by
    rw [hX, le_div_iff₀ hτpos]; linarith
  have hm2 : (m : ℝ) ≤ 2 * X := by linarith
  have hcalc : Λ / (4 * F) * (2 * X) = (1 + lb) * p / (2 * lb) * (ℓ * L) := by
    rw [hX, hτ, hLr']
    field_simp
    ring
  have hfac : (1 + lb) * p / (2 * lb) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  calc Λ / (4 * F) * m ≤ Λ / (4 * F) * (2 * X) := by
        apply mul_le_mul_of_nonneg_left hm2; positivity
    _ = (1 + lb) * p / (2 * lb) * (ℓ * L) := hcalc
    _ ≤ 1 * (ℓ * L) := by
        apply mul_le_mul_of_nonneg_right hfac; positivity
    _ = ℓ * L := one_mul _
theorem tendsto_bound (A B c : ℝ) (hc : 0 < c) :
    Tendsto (fun κ : ℝ => A * κ ^ c + B * Real.sqrt κ * Real.log (1 / κ)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun κ : ℝ => κ ^ c) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 c (Or.inr hc.le)).tendsto
    rw [Real.zero_rpow hc.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun κ : ℝ => Real.sqrt κ * Real.log (1 / κ)) (𝓝[>] 0) (𝓝 0) := by
    have := (tendsto_log_mul_rpow_nhdsGT_zero (r := 1 / 2) (by norm_num)).neg
    rw [neg_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with κ hκ
    rw [Real.sqrt_eq_rpow, one_div κ, Real.log_inv]; ring
  have := (h1.const_mul A).add ((h2.const_mul B))
  simp only [mul_zero, add_zero] at this
  refine this.congr' ?_
  filter_upwards with κ
  ring
end RandomIsetThreshold.Degree.T15
open MeasureTheory Filter Topology
open scoped ENNReal BigOperators
namespace RandomIsetThreshold.Degree.T15
open RandomIsetThreshold.Degree
theorem regime_mono {n r : ℕ} {p : unitInterval} {d d' ξ ξ' : ℝ} (hn : 1 ≤ n)
    (h : Regime n r p d ξ) (hd : d' ≤ d) (hξ : ξ ≤ ξ') : Regime n r p d' ξ' := by
  obtain ⟨h1, h2⟩ := h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (n : ℝ) ^ (r - 1) := pow_pos hn0 _
  refine ⟨le_trans (div_le_div_of_nonneg_right hd hpos.le) h1, le_trans h2 ?_⟩
  have : Real.rpow (n : ℝ) (-ξ') ≤ Real.rpow (n : ℝ) (-ξ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  linarith
theorem regime_facts {n r : ℕ} {p : unitInterval} {d ξ : ℝ} (hd : 0 < d) (hn : 1 ≤ n)
    (h : Regime n r p d ξ) :
    0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ d ≤ (n : ℝ) ^ (r - 1) * (p : ℝ) := by
  obtain ⟨h1, h2⟩ := h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (n : ℝ) ^ (r - 1) := pow_pos hn0 _
  have hr : 0 < Real.rpow (n : ℝ) (-ξ) := Real.rpow_pos_of_pos hn0 _
  refine ⟨lt_of_lt_of_le (div_pos hd hpos) h1, by linarith, ?_⟩
  rw [div_le_iff₀ hpos] at h1; linarith
theorem scale_pow (n r : ℕ) (hr : 2 ≤ r) (p : unitInterval)
    (h0 : 0 ≤ (Nat.factorial (r - 2) : ℝ) * Real.log ((n : ℝ) ^ (r - 1) * (p : ℝ)) /
      (-Real.log (1 - (p : ℝ)))) :
    scale n r p ^ (r - 1) = (Nat.factorial (r - 2) : ℝ) * Real.log ((n : ℝ) ^ (r - 1) * (p : ℝ)) /
      (-Real.log (1 - (p : ℝ))) := by
  unfold scale
  rw [Real.rpow_eq_pow, ← Real.rpow_natCast, ← Real.rpow_mul h0]
  have : 1 / ((r : ℝ) - 1) * ((r - 1 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_sub (by omega)]
    have : (1 : ℝ) < r := by exact_mod_cast (by omega : 1 < r)
    push_cast
    exact one_div_mul_cancel (by linarith)
  rw [this, Real.rpow_one]
theorem one_le_pLr (r : ℕ) (hr : 2 ≤ r) (p L : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (h : 4 * Real.exp 1 * (r : ℝ) / Real.rpow p (1 / ((r : ℝ) - 1)) ≤ L) :
    1 ≤ L ∧ 1 ≤ p * L ^ r := by
  set q := Real.rpow p (1 / ((r : ℝ) - 1)) with hq
  have hr1 : (1 : ℝ) < r := by exact_mod_cast (by omega : 1 < r)
  have hq0 : 0 < q := Real.rpow_pos_of_pos hp0 _
  have hq1 : q ≤ 1 := Real.rpow_le_one hp0.le hp1 (by
    have : (0 : ℝ) < (r : ℝ) - 1 := by linarith
    positivity)
  have hqp : q ^ (r - 1) = p := by
    rw [hq, Real.rpow_eq_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    have : 1 / ((r : ℝ) - 1) * ((r - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; exact one_div_mul_cancel (by linarith)
    rw [this, Real.rpow_one]
  have he : (1 : ℝ) ≤ 4 * Real.exp 1 * r := by
    have := Real.add_one_le_exp (1 : ℝ)
    nlinarith
  have hLq : 1 ≤ L * q := by
    have h' := h
    rw [div_le_iff₀ hq0] at h'
    nlinarith
  have hL1 : 1 ≤ L := by nlinarith
  refine ⟨hL1, ?_⟩
  have h1 : 1 ≤ (L * q) ^ r := one_le_pow₀ hLq
  have h2 : (L * q) ^ r = L ^ r * q ^ (r - 1) * q := by
    rw [mul_pow, mul_assoc, ← pow_succ]; congr 2; omega
  have h3 : L ^ r * q ^ (r - 1) * q ≤ L ^ r * q ^ (r - 1) := by
    have : 0 ≤ L ^ r * q ^ (r - 1) := by positivity
    nlinarith
  rw [hqp] at h2 h3
  linarith
end RandomIsetThreshold.Degree.T15
namespace RandomIsetThreshold.Degree
universe u_theorem_1_5
theorem _root_.solution
(r : ℕ) (hr : 2 ≤ r) (ε : ℝ) (hε : 0 < ε) :
    ∃ d γ : ℝ, 0 < d ∧ 0 < γ ∧
      ∀ δ : ℝ, 0 < δ → ∃ ξ : ℝ, 0 < ξ ∧ ∃ n₀ : ℕ, 0 < n₀ ∧
      ∃ κ : ℝ, (0 < κ ∧ κ < 1 / Real.exp 1) ∧
      ∀ n : ℕ, n₀ ≤ n → ∀ p : unitInterval, Regime n r p d ξ →
        1 ≤ (p : ℝ) * scale n r p ^ r ∧
        ∀ (Ω : Type u_theorem_1_5) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (f : Cube n r → Ω → Vector n), SeedMeasurable f →
          (∃ τ₀ : unitInterval,
            Real.sqrt κ / ((p : ℝ) * scale n r p ^ r) ≤ (τ₀ : ℝ) ∧
              noiseSensitivity p τ₀ μ f ≤ ENNReal.ofReal (κ * scale n r p)) →
          successProbability p μ f ε γ ≤ δ := by
  set ε' := min ε 1 with hε'
  have hε'pos : 0 < ε' := lt_min hε one_pos
  have hε'1 : ε' ≤ 1 := min_le_right _ _
  have hε'ε : ε' ≤ ε := min_le_left _ _
  obtain ⟨dA, hdA, ξA, hξA, hξA2, nA, hnA, H45⟩ := lemma_4_5 r hr ε' ⟨hε'pos, hε'1⟩
  obtain ⟨dB, hdB, ξB, hξB, nB, hnB, H47⟩ := claim_4_7 r hr 1 one_pos
  set K := blockCount ε' with hK
  have hK1 : 1 ≤ K := by
    rw [hK, blockCount, Nat.one_le_ceil_iff]; positivity
  have he1 : (1 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hd : 0 < max dA dB := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨max dA dB, tolerance ε', hd, by unfold tolerance; positivity, ?_⟩
  intro δ hδ
  set F : ℝ := (Nat.factorial (r - 2) : ℝ) with hF
  have hFpos : 0 < F := by rw [hF]; exact_mod_cast Nat.factorial_pos _
  set c : ℝ := 1 / (32 * (r : ℝ) * ((r : ℝ) - 1) * F * K) with hc
  have hr1 : (1 : ℝ) < r := by exact_mod_cast (by omega : 1 < r)
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
  have hcpos : 0 < c := by
    rw [hc]; have : (0 : ℝ) < (r : ℝ) - 1 := by linarith
    positivity
  set A : ℝ := 3 * Real.exp (2 * K) with hA
  set B : ℝ := 200 ^ 2 / ε' with hB
  have hT := T15.tendsto_bound A B c hcpos
  have hev1 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), A * κ ^ c + B * Real.sqrt κ * Real.log (1 / κ) < δ ^ 2 :=
    (tendsto_order.1 hT).2 _ (by positivity)
  have hev2 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), κ < 1 / Real.exp 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
  have hev3 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), 0 < κ := self_mem_nhdsWithin
  obtain ⟨κ, hκB, hκe, hκ0⟩ := (hev1.and (hev2.and hev3)).exists
  obtain ⟨ξC, hξC, nC, hnC, H41⟩ := claim_4_1 r hr κ ⟨hκ0, hκe⟩
  set ξ := min ξA (min ξB ξC) with hξ
  have hξpos : 0 < ξ := lt_min hξA (lt_min hξB hξC)
  have hξA' : ξ ≤ ξA := min_le_left _ _
  have hξB' : ξ ≤ ξB := le_trans (min_le_right _ _) (min_le_left _ _)
  have hξC' : ξ ≤ ξC := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨ξ, hξpos, max nA (max nB nC), lt_of_lt_of_le (by omega) (le_max_left _ _), κ,
    ⟨hκ0, hκe⟩, ?_⟩
  intro n hn p hreg
  have hnA' : nA ≤ n := le_trans (le_max_left _ _) hn
  have hnB' : nB ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnC' : nC ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn4 : 4 ≤ n := le_trans hnA hnA'
  have hn1 : 1 ≤ n := by omega
  have hregA : Regime n r p dA ξ := T15.regime_mono hn1 hreg (le_max_left _ _) le_rfl
  have hregB : Regime n r p dB ξ := T15.regime_mono hn1 hreg (le_max_right _ _) le_rfl
  have hregE : Regime n r p (Real.exp 1) ξ := T15.regime_mono hn1 hreg (by
    exact le_trans hdA (le_max_left _ _)) le_rfl
  obtain ⟨hp0, hp1, hdp⟩ := T15.regime_facts (by linarith) hn1 hregA
  set L := scale n r p with hLdef
  have h47 := H47 dB ξ le_rfl hξpos hξB' n hnB' p hregB
  obtain ⟨hL1, hpL⟩ := T15.one_le_pLr r hr p L hp0 hp1.le
    (le_trans h47 (by rw [one_mul, min_self]))
  refine ⟨hpL, ?_⟩
  intro Ω _ μ _ f hf hnoise
  have hmono : successProbability p μ f ε (tolerance ε') ≤
      successProbability p μ f ε' (tolerance ε') := by
    unfold successProbability
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro z hz
    obtain ⟨I, hI1, hI2, hI3⟩ := hz
    refine ⟨I, hI1, le_trans ?_ hI2, hI3⟩
    have : 0 ≤ scale n r p := by linarith
    exact mul_le_mul_of_nonneg_right (by linarith) this
  refine le_trans hmono ?_
  set s := successProbability p μ f ε' (tolerance ε') with hs
  have hs0 : 0 ≤ s := measureReal_nonneg
  have hτ : noiseRate n r p κ ≤ 1 / 2 := H41 ξ hξpos hξC' n hnC' p hregE
  have hξ2 : ξ ≤ 1 / 2 := le_trans hξA' hξA2
  have h42 := lemma_4_2 n r hr hn4 p ε' κ ⟨hε'pos, hε'1⟩ ⟨hκ0, hκe⟩ ξ ⟨hξpos, hξ2⟩ hregE hτ μ f hf
  have h43 := lemma_4_3 n r hr hn4 p ε' κ ⟨hε'pos, hε'1⟩ ⟨hκ0, hκe⟩ ξ ⟨hξpos, hξ2⟩ hregE hτ μ f hf
  have h44 := lemma_4_4 n r hr hn4 p ε' κ ⟨hε'pos, hε'1⟩ ⟨hκ0, hκe⟩ ξ ⟨hξpos, hξ2⟩ hregE hτ μ f hf
    hnoise
  have h45 := H45 (max dA dB) ξ (le_max_left _ _) hξpos hξA' n hnA' p hreg κ ⟨hκ0, hκe⟩ hτ Ω μ f hf
  obtain ⟨hM, hO, hC⟩ := h45
  set T := horizon n r p ε' κ with hTdef
  set ell := Real.log ((n : ℝ) ^ (r - 1) * (p : ℝ)) with hell
  set m := blockLength n r p κ with hmdef
  have hTm : T = m * K := rfl
  set lb := -Real.log (1 - (p : ℝ)) with hlbdef
  have hlb : (p : ℝ) ≤ lb := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 - (p : ℝ))
    rw [hlbdef]; linarith
  have hlbpos : 0 < lb := lt_of_lt_of_le hp0 hlb
  have hell1 : 1 ≤ ell := by
    rw [hell]
    have hdpos : 0 < dA := by linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log dA := Real.log_le_log (by positivity) hdA
      _ ≤ _ := Real.log_le_log hdpos (le_trans (le_of_eq rfl) hdp)
  have hLpow : L ^ (r - 1) = F * ell / lb := by
    rw [hLdef, hF, hell, hlbdef]
    apply T15.scale_pow n r hr p
    rw [← hlbdef, ← hell]
    positivity
  have hΛ : 1 < Real.log (1 / κ) := by
    have h1 : Real.exp 1 < 1 / κ := by
      rw [lt_div_iff₀ hκ0]; rw [lt_div_iff₀ (Real.exp_pos 1)] at hκe; linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (1 / κ) := Real.log_lt_log (Real.exp_pos 1) h1
  have hτdef : noiseRate n r p κ = Real.log (1 / κ) / ((p : ℝ) * L ^ r) := rfl
  have hm : (m : ℝ) ≤ (1 + lb) / noiseRate n r p κ + 1 := by
    have hlog : Real.log (Real.exp 1 / (1 - (p : ℝ))) = 1 + lb := by
      rw [Real.log_div (Real.exp_pos 1).ne' (by linarith), Real.log_exp, hlbdef]; ring
    have hτpos : 0 < noiseRate n r p κ := by rw [hτdef]; positivity
    have := Nat.ceil_lt_add_one (show 0 ≤ Real.log (Real.exp 1 / (1 - (p : ℝ))) /
      noiseRate n r p κ by rw [hlog]; positivity)
    rw [hmdef]
    simp only [blockLength]
    rw [hlog] at this ⊢
    linarith
  have hblock := T15.block_bound (p : ℝ) lb ell L (Real.log (1 / κ)) F (noiseRate n r p κ) m r hr
    hp0 hp1.le hlb (by linarith) (by linarith) hFpos hLpow (by linarith) hτdef hτ hm
  have hm1 : 1 ≤ m := by
    have hτpos : 0 < noiseRate n r p κ := by rw [hτdef]; positivity
    have : (1 : ℝ) ≤ m := by
      have hlog : Real.log (Real.exp 1 / (1 - (p : ℝ))) = 1 + lb := by
        rw [Real.log_div (Real.exp_pos 1).ne' (by linarith), Real.log_exp, hlbdef]; ring
      have h1 : 2 ≤ Real.log (Real.exp 1 / (1 - (p : ℝ))) / noiseRate n r p κ := by
        rw [hlog, le_div_iff₀ hτpos]; linarith
      rw [hmdef, blockLength]
      exact le_trans (by linarith) (Nat.le_ceil _)
    exact_mod_cast this
  have hT1 : 1 ≤ T := by rw [hTm]; exact le_trans (by norm_num) (Nat.mul_le_mul hm1 hK1)
  set a := ell * L / (4 * (r : ℝ) * ((r : ℝ) - 1)) with hadef
  have hden : 1 ≤ 4 * (r : ℝ) * ((r : ℝ) - 1) := by
    have h2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have h3 : (1 : ℝ) ≤ r - 1 := by linarith
    have := mul_le_mul h2 h3 (by norm_num) (by linarith)
    linarith
  have ha0 : 0 ≤ a := by rw [hadef]; positivity
  have haL : a ≤ ell * L := by
    rw [hadef, div_le_iff₀ (by linarith)]
    have : 0 ≤ ell * L := by positivity
    exact le_mul_of_one_le_right this hden
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  have hT2 : (T : ℝ) ^ 2 ≤ (T : ℝ) ^ (4 * K) := pow_le_pow_right₀ hTr (by omega)
  have hT2K : (T : ℝ) ^ (2 * K) ≤ (T : ℝ) ^ (4 * K) := pow_le_pow_right₀ hTr (by omega)
  have hexp : Real.exp (-ell * L) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
  have hexpC : Real.exp (-ell * L / (4 * (r : ℝ) * ((r : ℝ) - 1))) = Real.exp (-a) := by
    rw [hadef]; ring_nf
  set PES := sectionProbability (n := n) (r := r) p κ μ (eventE p ε' κ f ∩ eventS p ε' κ f)
    with hPES
  have hPbound : PES ≤ 3 * (T : ℝ) ^ (4 * K) * Real.exp (-a) := by
    refine le_trans h42 ?_
    have hT4 : 0 ≤ (T : ℝ) ^ (4 * K) := by positivity
    have e1 : (T : ℝ) ^ 2 * Real.exp (-ell * L) ≤ (T : ℝ) ^ (4 * K) * Real.exp (-a) :=
      mul_le_mul hT2 hexp (Real.exp_pos _).le hT4
    have e2 : (T : ℝ) ^ (4 * K) * Real.exp (-ell * L) ≤ (T : ℝ) ^ (4 * K) * Real.exp (-a) :=
      mul_le_mul_of_nonneg_left hexp hT4
    have e3 : (T : ℝ) ^ (2 * K) * Real.exp (-ell * L / (4 * (r : ℝ) * ((r : ℝ) - 1))) ≤
        (T : ℝ) ^ (4 * K) * Real.exp (-a) := by
      rw [hexpC]; exact mul_le_mul_of_nonneg_right hT2K (Real.exp_pos _).le
    have hM' := hM
    have hO' := hO
    have hC' := hC
    linarith
  set q := sectionProbability (n := n) (r := r) p κ μ (eventS01 p ε' f)ᶜ with hq
  set x := max (s ^ 2 - q) 0 with hx
  have hx0 : 0 ≤ x := le_max_right _ _
  have hxb := T15.key_root_bound x PES a T K hT1 hx0 ha0 h43 hPbound
  have hca : c * Real.log (1 / κ) ≤ a / (2 * T) := by
    have hTpos : (0 : ℝ) < T := by linarith
    rw [le_div_iff₀ (by positivity), hc, hadef]
    have hmK : (T : ℝ) = m * K := by rw [hTm]; push_cast; ring
    rw [hmK]
    have hr0 : (0 : ℝ) < 4 * (r : ℝ) * ((r : ℝ) - 1) := by linarith
    rw [le_div_iff₀ hr0]
    have : 1 / (32 * (r : ℝ) * ((r : ℝ) - 1) * F * K) * Real.log (1 / κ) * (2 * (m * K)) *
        (4 * r * (r - 1)) = Real.log (1 / κ) / (4 * F) * m := by
      have hrne : (r : ℝ) - 1 ≠ 0 := by linarith
      have hrne' : (r : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    rw [this]; exact hblock
  have hexpk : Real.exp (-(a / (2 * T))) ≤ κ ^ c := by
    rw [Real.rpow_def_of_pos hκ0]
    apply Real.exp_le_exp.mpr
    have : Real.log (1 / κ) = -Real.log κ := by rw [one_div, Real.log_inv]
    rw [this] at hca
    linarith
  have hs2 : s ^ 2 < δ ^ 2 := by
    have h1 := T15.sq_le_max_add s q
    have h2 : x ≤ A * κ ^ c := by
      refine le_trans hxb ?_
      rw [hA]
      exact mul_le_mul_of_nonneg_left hexpk (by positivity)
    have h3 : q ≤ B * Real.sqrt κ * Real.log (1 / κ) := by
      rw [hB]; exact h44
    rw [← hx] at h1
    linarith
  exact (pow_lt_pow_iff_left₀ hs0 hδ.le (by norm_num)).1 hs2 |>.le
end RandomIsetThreshold.Degree
