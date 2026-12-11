-- Prove2me | solution 1 for SqueezeSense.theorem_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-11T19:44:25.506657+00:00
-- url     : https://prove2.me/submissions/4503a13f-db83-4325-8965-2c0350d9f39e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_b0.hex_c0.Def_SqueezeSense_GaussProtocol
import Definitions.hex_30.hex_56.Def_SqueezeSense_Protocols
import Theorems.hex_cc.hex_ed.Thm_SqueezeSense_theorem_15
import Theorems.hex_5f.hex_14.Thm_SqueezeSense_theorem_20

open MeasureTheory ProbabilityTheory Filter Topology
open SqueezeSense

/-!
# Theorem 1 of arXiv:2609.38678v1

Exponential separations in sensing time-varying signals with a single squeezed mode:
the squeezing scale `sqrt (log T)` separates polynomial from `exp (T^(1-o(1)))` sensing
time, for the CV Learning Parity problem (Problem 14) and the CV Hypothesis Testing
problem (Problem 19, with the hypotheses of Problem 2).

The proof is a reduction to the platform theorems `SqueezeSense.theorem_15` (complexity
of CV Learning Parity) and `SqueezeSense.theorem_20` (complexity of CV Hypothesis
Testing), together with the analytic bookkeeping that turns their explicit bounds into
the asymptotic statements of Theorem 1.
-/


namespace SqueezeThm1
lemma pmf_sum_toReal {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) : ∑ a, (p a).toReal = 1 := by
  have h1 : (∑ a, p a) = 1 := by
    rw [← PMF.toMeasure_apply_finset (p := p) (s := Finset.univ)]
    simp
  calc ∑ a, (p a).toReal = (∑ a, p a).toReal := by
        rw [ENNReal.toReal_sum]
        exact fun a _ => PMF.apply_ne_top p a
    _ = 1 := by rw [h1, ENNReal.toReal_one]

lemma l1Dist_le_two {T : ℕ} (p q : PMF (Fin T → Bool)) : l1Dist p q ≤ 2 := by
  have hp := pmf_sum_toReal p
  have hq := pmf_sum_toReal q
  unfold l1Dist
  calc ∑ x, |(p x).toReal - (q x).toReal|
      ≤ ∑ x, ((p x).toReal + (q x).toReal) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have h1 : 0 ≤ (p x).toReal := ENNReal.toReal_nonneg
        have h2 : 0 ≤ (q x).toReal := ENNReal.toReal_nonneg
        rw [abs_le]; constructor <;> linarith
    _ = ∑ x, (p x).toReal + ∑ x, (q x).toReal := Finset.sum_add_distrib
    _ = 2 := by rw [hp, hq]; norm_num

lemma l1Dist_nonneg {T : ℕ} (p q : PMF (Fin T → Bool)) : 0 ≤ l1Dist p q := by
  unfold l1Dist
  exact Finset.sum_nonneg fun x _ => abs_nonneg _

lemma choose_sum_le {T c : ℕ} (hTc : c ≤ T) (hT : 1 ≤ T) :
    ∑ r ∈ Finset.range c, (T.choose r : ℝ) ≤ (c : ℝ) * (T : ℝ) ^ c := by
  have hterm : ∀ r ∈ Finset.range c, (T.choose r : ℝ) ≤ (T : ℝ) ^ c := by
    intro r hr
    have hrc : r ≤ c := Nat.le_of_lt (Finset.mem_range.mp hr)
    have h1 : (T.choose r : ℝ) ≤ (T : ℝ) ^ r := by
      exact_mod_cast Nat.choose_le_pow T r
    have h2 : (T : ℝ) ^ r ≤ (T : ℝ) ^ c := by
      apply pow_le_pow_right₀ _ hrc
      exact_mod_cast hT
    linarith
  calc ∑ r ∈ Finset.range c, (T.choose r : ℝ)
      ≤ ∑ r ∈ Finset.range c, (T : ℝ) ^ c := Finset.sum_le_sum hterm
    _ = (c : ℝ) * (T : ℝ) ^ c := by
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

lemma eventually_rpow_ge {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    ∀ᶠ T : ℕ in atTop, C ≤ (T:ℝ)^δ := by
  have ht : Tendsto (fun x : ℝ => x^δ) atTop atTop := tendsto_rpow_atTop hδ
  have h1 : Tendsto (fun T : ℕ => (T:ℝ)^δ) atTop atTop := ht.comp tendsto_natCast_atTop_atTop
  exact h1.eventually (eventually_ge_atTop C)

lemma log_le_thousand_rpow (T : ℕ) (hT : 1 ≤ T) :
    Real.log (T:ℝ) ≤ 1000 * (T:ℝ)^(0.001:ℝ) := by
  have hTpos : (0:ℝ) < (T:ℝ) := by exact_mod_cast (by omega : 0 < T)
  have h := Real.log_le_rpow_div (le_of_lt hTpos) (by norm_num : (0:ℝ) < 0.001)
  have h2 : (T:ℝ)^(0.001:ℝ)/(0.001:ℝ) = 1000 * (T:ℝ)^(0.001:ℝ) := by
    rw [div_eq_mul_inv]; ring
  linarith

lemma sum_choose_bound (c : ℕ → ℕ) (K : ℝ)
    (hcT : ∀ T, 1 ≤ T → (c T : ℝ) ≤ K * (T:ℝ)^(0.99:ℝ))
    (hc : ∀ T, 1 ≤ T → c T ≤ T) :
    ∀ᶠ T : ℕ in atTop,
      ∑ r ∈ Finset.range (c T), (T.choose r : ℝ) ≤ Real.exp ((T:ℝ)^(0.999:ℝ)) := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_rpow_ge (by norm_num : (0:ℝ) < 0.998) 2000,
    eventually_rpow_ge (by norm_num : (0:ℝ) < 0.008) (max 1 (2000 * K)),
    eventually_rpow_ge (by norm_num : (0:ℝ) < 0.999) 0] with T hT hbig hbig2 hnn
  have hTpos : (0:ℝ) < (T:ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hT1 : (1:ℝ) ≤ (T:ℝ) := by exact_mod_cast hT
  have hlogpos : 0 ≤ Real.log (T:ℝ) := Real.log_nonneg hT1
  have hlog1 : Real.log (T:ℝ) ≤ (T:ℝ)^(0.999:ℝ)/2 := by
    have hsp : (T:ℝ)^(0.999:ℝ) = (T:ℝ)^(0.001:ℝ) * (T:ℝ)^(0.998:ℝ) := by
      rw [← Real.rpow_add hTpos]; norm_num
    have h2 : (2000:ℝ) ≤ (T:ℝ)^(0.998:ℝ) := hbig
    have h3 : 1000 * (T:ℝ)^(0.001:ℝ) ≤ (T:ℝ)^(0.999:ℝ)/2 := by
      rw [hsp]; nlinarith [Real.rpow_pos_of_pos hTpos (0.001:ℝ)]
    linarith [log_le_thousand_rpow T hT]
  have hlog2 : K * (T:ℝ)^(0.99:ℝ) * Real.log (T:ℝ) ≤ (T:ℝ)^(0.999:ℝ)/2 := by
    rcases le_or_gt 0 K with hK | hK
    · have hsp : (T:ℝ)^(0.999:ℝ) = (T:ℝ)^(0.991:ℝ) * (T:ℝ)^(0.008:ℝ) := by
        rw [← Real.rpow_add hTpos]; norm_num
      have h2 : (2000 * K:ℝ) ≤ (T:ℝ)^(0.008:ℝ) := by
        refine le_trans ?_ hbig2
        exact le_max_right _ _
      have h3 : 1000 * K * (T:ℝ)^(0.001:ℝ) * (T:ℝ)^(0.99:ℝ) ≤ (T:ℝ)^(0.999:ℝ)/2 := by
        have hsp2 : (T:ℝ)^(0.991:ℝ) = (T:ℝ)^(0.001:ℝ) * (T:ℝ)^(0.99:ℝ) := by
          rw [← Real.rpow_add hTpos]; norm_num
        have hab : (0:ℝ) < (T:ℝ)^(0.001:ℝ) * (T:ℝ)^(0.99:ℝ) := by positivity
        have h8 : (0:ℝ) < (T:ℝ)^(0.008:ℝ) := Real.rpow_pos_of_pos hTpos _
        calc 1000 * K * (T:ℝ)^(0.001:ℝ) * (T:ℝ)^(0.99:ℝ)
            = (1000 * K) * ((T:ℝ)^(0.001:ℝ) * (T:ℝ)^(0.99:ℝ)) := by ring
          _ ≤ ((T:ℝ)^(0.008:ℝ)/2) * ((T:ℝ)^(0.001:ℝ) * (T:ℝ)^(0.99:ℝ)) := by
              apply mul_le_mul_of_nonneg_right _ (le_of_lt hab)
              linarith
          _ = (T:ℝ)^(0.991:ℝ) * (T:ℝ)^(0.008:ℝ) / 2 * 1 := by rw [hsp2]; ring
          _ = (T:ℝ)^(0.999:ℝ)/2 := by rw [← hsp]; ring
      have h4 := log_le_thousand_rpow T hT
      nlinarith [h3, h4, Real.rpow_pos_of_pos hTpos (0.99:ℝ), Real.rpow_pos_of_pos hTpos (0.001:ℝ)]
    · have hKle : K * (T:ℝ)^(0.99:ℝ) ≤ 0 := by
        have := Real.rpow_pos_of_pos hTpos (0.99:ℝ)
        nlinarith
      have := mul_nonpos_of_nonpos_of_nonneg hKle hlogpos
      linarith [Real.rpow_pos_of_pos hTpos (0.999:ℝ)]
  have hsum1 : ∑ r ∈ Finset.range (c T), (T.choose r : ℝ) ≤ (c T : ℝ) * (T:ℝ)^(c T) :=
    choose_sum_le (hc T hT) hT
  have hpowmono : (c T : ℝ) * (T:ℝ)^(c T) ≤ (T:ℝ)^(c T + 1) := by
    have h2 : (c T : ℝ) ≤ (T:ℝ) := by exact_mod_cast hc T hT
    have h3 : (0:ℝ) ≤ (T:ℝ)^(c T) := by positivity
    calc (c T : ℝ) * (T:ℝ)^(c T) ≤ (T:ℝ) * (T:ℝ)^(c T) :=
          mul_le_mul_of_nonneg_right h2 h3
      _ = (T:ℝ)^(c T + 1) := by rw [pow_succ']
  have hexp : (T:ℝ)^(c T + 1) = Real.exp (Real.log (T:ℝ) * ((c T : ℝ) + 1)) := by
    rw [← Real.rpow_natCast (T:ℝ) (c T + 1), Real.rpow_def_of_pos hTpos]
    push_cast
    ring
  have harg : Real.log (T:ℝ) * ((c T : ℝ) + 1) ≤ (T:ℝ)^(0.999:ℝ) := by
    have : Real.log (T:ℝ) * ((c T : ℝ) + 1) = (c T : ℝ) * Real.log (T:ℝ) + Real.log (T:ℝ) := by ring
    rw [this]
    have h1 : (c T : ℝ) * Real.log (T:ℝ) ≤ K * (T:ℝ)^(0.99:ℝ) * Real.log (T:ℝ) := by
      have := Real.rpow_pos_of_pos hTpos (0.99:ℝ)
      nlinarith [hcT T hT, hlogpos]
    linarith [hlog2, hlog1, h1]
  calc ∑ r ∈ Finset.range (c T), (T.choose r : ℝ) ≤ (c T : ℝ) * (T:ℝ)^(c T) := hsum1
    _ ≤ (T:ℝ)^(c T + 1) := hpowmono
    _ = Real.exp (Real.log (T:ℝ) * ((c T : ℝ) + 1)) := hexp
    _ ≤ Real.exp ((T:ℝ)^(0.999:ℝ)) := Real.exp_le_exp.mpr harg

lemma exp5_big : (143:ℝ) ≤ Real.exp 5 := by
  have h1 : (2.7:ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 : Real.exp 5 = Real.exp 1 ^ 5 := by
    have h : (5:ℝ) = (5:ℝ) * 1 := by norm_num
    rw [h]; exact Real.exp_nat_mul 1 5
  rw [h2]
  have h3 : (2.7:ℝ)^5 ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (le_of_lt h1) 5
  norm_num at h3 ⊢
  linarith

lemma exp100_big : (3600:ℝ) ≤ Real.exp 100 := by
  have h2 : Real.exp 100 = Real.exp 5 ^ 20 := by
    have h : (100:ℝ) = (20:ℝ) * 5 := by norm_num
    rw [h]; exact Real.exp_nat_mul 5 20
  rw [h2]
  have h3 : (143:ℝ)^20 ≤ Real.exp 5 ^ 20 := pow_le_pow_left₀ (by norm_num) exp5_big 20
  have h4 : (3600:ℝ) ≤ (143:ℝ)^20 := by norm_num
  linarith

lemma exp60_big : (100:ℝ) ≤ Real.exp 60 := by
  have h2 : Real.exp 60 = Real.exp 5 ^ 12 := by
    have h : (60:ℝ) = (12:ℝ) * 5 := by norm_num
    rw [h]; exact Real.exp_nat_mul 5 12
  rw [h2]
  have h3 : (143:ℝ)^12 ≤ Real.exp 5 ^ 12 := pow_le_pow_left₀ (by norm_num) exp5_big 12
  have h4 : (100:ℝ) ≤ (143:ℝ)^12 := by norm_num
  linarith

noncomputable def epsOf (zf : ℕ → ℝ) : ℕ → ℝ :=
  fun T => if T < 3 then 1 else (25 * zf T ^ 2 + 100) / Real.log (T:ℝ)

lemma epsOf_tendsto (zf : ℕ → ℝ)
    (h : Tendsto (fun T : ℕ => zf T / Real.sqrt (Real.log T)) atTop (𝓝 0)) :
    Tendsto (epsOf zf) atTop (𝓝 0) := by
  have hsq : Tendsto (fun T : ℕ => (zf T / Real.sqrt (Real.log T)) ^ 2) atTop (𝓝 0) := by
    have hh := h.mul h
    simpa [pow_two] using hh
  have h25 : Tendsto (fun T : ℕ => 25 * (zf T / Real.sqrt (Real.log T)) ^ 2) atTop (𝓝 0) := by
    simpa using hsq.const_mul 25
  have hlog : Tendsto (fun T : ℕ => Real.log (T:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun T : ℕ => (Real.log (T:ℝ))⁻¹) atTop (𝓝 0) := hlog.inv_tendsto_atTop
  have h100 : Tendsto (fun T : ℕ => 100 * (Real.log (T:ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using hinv.const_mul 100
  have hsum : Tendsto (fun T : ℕ => 25 * (zf T / Real.sqrt (Real.log T))^2 + 100 * (Real.log (T:ℝ))⁻¹)
      atTop (𝓝 0) := by
    simpa using h25.add h100
  refine Tendsto.congr' ?_ hsum
  filter_upwards [eventually_ge_atTop 3] with T hT
  have hlt : ¬ T < 3 := by omega
  simp only [epsOf, hlt, if_false]
  have hlogpos : 0 < Real.log (T:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  rw [div_pow, Real.sq_sqrt (le_of_lt hlogpos), div_eq_mul_inv, div_eq_mul_inv]
  ring

lemma inv_sq_le (T : ℕ) (hT : 1 ≤ T) {K a L : ℝ} (hK : 0 < K)
    (h : 1 / (K * (T : ℝ) ^ a) ≤ L / 2) :
    0 < L ∧ 1 / L ^ 2 ≤ K ^ 2 * ((T : ℝ) ^ a) ^ 2 / 4 := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hden : 0 < K * (T : ℝ) ^ a := mul_pos hK (Real.rpow_pos_of_pos hTpos a)
  have h2 : 2 * (1 / (K * (T : ℝ) ^ a)) ≤ L := by
    have : 2 * (L / 2) = L := by ring
    linarith
  rw [mul_one_div] at h2
  have h2pos : 0 < 2 / (K * (T : ℝ) ^ a) := by positivity
  have hLpos : 0 < L := by linarith
  have hsq : (2 / (K * (T : ℝ) ^ a)) ^ 2 ≤ L ^ 2 :=
    pow_le_pow_left₀ (le_of_lt h2pos) h2 2
  have hinv : 1 / L ^ 2 ≤ 1 / ((2 / (K * (T : ℝ) ^ a)) ^ 2) :=
    one_div_le_one_div_of_le (by positivity) hsq
  have heq : 1 / ((2 / (K * (T : ℝ) ^ a)) ^ 2) = K ^ 2 * ((T : ℝ) ^ a) ^ 2 / 4 := by
    field_simp
    ring
  rw [heq] at hinv
  exact ⟨hLpos, hinv⟩

/-- **D2-HT**: the second half of the third conjunct of Theorem 1. -/
theorem dir2_ht (zf : ℕ → ℝ) (hz : ∀ T, 1 ≤ zf T)
    (c : ℕ → ℕ) (p q : (T : ℕ) → PMF (Fin T → Bool)) (hfam : Problem2Family c p q)
    (h : Tendsto (fun T : ℕ => zf T / Real.sqrt (Real.log T)) atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → 1 ≤ T →
      ∀ (φ : ℝ → ℝ), IsPulseShape φ → ∀ (S : ℝ) (G : GTree Bool),
        IsGaussProtocol (zf T) S (pulsedSig φ) G → Solves19 T (pulsedSig φ) (p T) (q T) G →
          Real.exp ((T : ℝ) ^ (1 - ε T)) ≤ S := by
  obtain ⟨hc1, hcK, hmm, hdist⟩ := hfam
  obtain ⟨K, hcK'⟩ := hcK
  obtain ⟨K2, a, hK2, hdist'⟩ := hdist
  refine ⟨epsOf zf, epsOf_tendsto zf h, ?_⟩
  have hεsmall : ∀ᶠ T : ℕ in atTop, epsOf zf T ≤ (0.001:ℝ) :=
    (epsOf_tendsto zf h).eventually (Iic_mem_nhds (by norm_num : (0:ℝ) < 0.001))
  have hsum := sum_choose_bound c K hcK' (fun T hT => (hc1 T hT).2)
  have hcbig : ∀ᶠ T : ℕ in atTop, (c T : ℝ) - 1 ≤ (T:ℝ)/2 := by
    filter_upwards [eventually_rpow_ge (by norm_num : (0:ℝ) < 0.01) (max 1 (2 * |K| + 2)),
      eventually_ge_atTop 1] with T hT' hT
    have hTpos : (0:ℝ) < (T:ℝ) := by exact_mod_cast (by omega : 0 < T)
    have hc := hcK' T hT
    rcases le_or_gt 0 K with hK | hK
    · have h2 : 2 * K ≤ (T:ℝ)^(0.01:ℝ) := by
        refine le_trans ?_ hT'
        have : K ≤ |K| := le_abs_self K
        linarith [le_max_right (1:ℝ) (2 * |K| + 2)]
      have hsp : (T:ℝ)^(1:ℝ) = (T:ℝ)^(0.99:ℝ) * (T:ℝ)^(0.01:ℝ) := by
        rw [← Real.rpow_add hTpos]; norm_num
      have hTm : (T:ℝ) = (T:ℝ)^(0.99:ℝ) * (T:ℝ)^(0.01:ℝ) := by rw [← hsp, Real.rpow_one]
      have hp : (0:ℝ) < (T:ℝ)^(0.99:ℝ) := Real.rpow_pos_of_pos hTpos _
      have h3 : K * (T:ℝ)^(0.99:ℝ) ≤ (T:ℝ)/2 := by
        have h4 := mul_le_mul_of_nonneg_right h2 (le_of_lt hp)
        have h4' : 2 * (K * (T:ℝ)^(0.99:ℝ)) ≤ (T:ℝ) := by
          calc 2 * (K * (T:ℝ)^(0.99:ℝ)) = 2 * K * (T:ℝ)^(0.99:ℝ) := by ring
            _ ≤ (T:ℝ)^(0.01:ℝ) * (T:ℝ)^(0.99:ℝ) := h4
            _ = (T:ℝ) := by rw [mul_comm]; exact hTm.symm
        calc K * (T:ℝ)^(0.99:ℝ) = (2 * (K * (T:ℝ)^(0.99:ℝ)))/2 := by ring
          _ ≤ (T:ℝ)/2 := div_le_div_of_nonneg_right h4' (by norm_num : (0:ℝ) ≤ 2)
      have h6 : (c T : ℝ) ≤ (T:ℝ)/2 := le_trans hc h3
      linarith
    · have hle : K * (T:ℝ)^(0.99:ℝ) ≤ 0 := by
        have hp := Real.rpow_pos_of_pos hTpos (0.99:ℝ)
        nlinarith
      have h1 : (c T : ℝ) ≤ 0 := le_trans hc hle
      have h2 : (0:ℝ) ≤ (T:ℝ)/2 := by positivity
      linarith
  have hkey : ∀ᶠ T : ℕ in atTop,
      (T:ℝ)^(1 - epsOf zf T) + (T:ℝ)^(0.999:ℝ) + 60 ≤
        Real.exp ((-25:ℝ) * (zf T)^2) / 30 * ((T:ℝ) - ((c T : ℝ) - 1)) := by
    filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop 1, hεsmall,
      eventually_rpow_ge (by norm_num : (0:ℝ) < 0.001) 0,
      eventually_rpow_ge (by norm_num : (0:ℝ) < 0.999) 2, hcbig] with T h3 hT hε hε0 hE2 hcb
    have hTpos : (0:ℝ) < (T:ℝ) := by exact_mod_cast (by omega : 0 < T)
    have hlogpos : 0 < Real.log (T:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
    have hεeq : epsOf zf T = (25 * zf T ^ 2 + 100) / Real.log (T:ℝ) := by
      simp only [epsOf, show ¬ T < 3 from by omega, if_false]
    set e := epsOf zf T with he
    set y := (T:ℝ)^(1 - e) with hydef
    set E := Real.exp ((T:ℝ)^(0.999:ℝ)) with hEdef
    have hypos : 0 < y := Real.rpow_pos_of_pos hTpos _
    have hEpos : 0 < E := Real.exp_pos _
    have hy2 : 2 ≤ y := by
      rw [hydef]
      refine le_trans hE2 ?_
      exact (Real.rpow_le_rpow_left_iff (by exact_mod_cast (by omega : 1 < T))).mpr (by linarith)
    have hexpeq : Real.exp ((-25:ℝ) * (zf T)^2) = Real.exp 100 * (T:ℝ)^(-e) := by
      have h1 : (-25:ℝ) * (zf T)^2 = 100 + (-e) * Real.log (T:ℝ) := by
        rw [hεeq]; field_simp; ring
      rw [h1, Real.exp_add, Real.rpow_def_of_pos hTpos]
      ring_nf
    have hsplit : (T:ℝ)^(1 - e) = (T:ℝ)^(-e) * (T:ℝ) := by
      rw [show (1:ℝ) - e = -e + 1 by ring, Real.rpow_add hTpos, Real.rpow_one]
    have hexp100 : (3600:ℝ) ≤ Real.exp 100 := exp100_big
    have hA60 : 60 * y ≤ Real.exp ((-25:ℝ) * (zf T)^2) / 30 * ((T:ℝ) - ((c T : ℝ) - 1)) := by
      rw [hexpeq, hydef, hsplit]
      have hp1 : (0:ℝ) < (T:ℝ)^(-e) := Real.rpow_pos_of_pos hTpos _
      have hv : (T:ℝ)/2 ≤ (T:ℝ) - ((c T : ℝ) - 1) := by linarith
      have step1 : (3600:ℝ) * ((T:ℝ)^(-e) * ((T:ℝ)/2)) / 30
          ≤ Real.exp 100 * (T:ℝ)^(-e) / 30 * ((T:ℝ) - ((c T : ℝ) - 1)) := by
        have h1 : (0:ℝ) ≤ (T:ℝ)^(-e) / 30 := by positivity
        calc (3600:ℝ) * ((T:ℝ)^(-e) * ((T:ℝ)/2)) / 30
            = (T:ℝ)^(-e)/30 * (3600 * ((T:ℝ)/2)) := by ring
          _ ≤ (T:ℝ)^(-e)/30 * (Real.exp 100 * ((T:ℝ) - ((c T : ℝ) - 1))) := by
              apply mul_le_mul_of_nonneg_left _ h1
              nlinarith [hexp100, hv]
          _ = Real.exp 100 * (T:ℝ)^(-e) / 30 * ((T:ℝ) - ((c T : ℝ) - 1)) := by ring
      calc 60 * ((T:ℝ)^(-e) * (T:ℝ)) = (3600:ℝ) * ((T:ℝ)^(-e) * ((T:ℝ)/2)) / 30 := by ring
        _ ≤ Real.exp 100 * (T:ℝ)^(-e) / 30 * ((T:ℝ) - ((c T : ℝ) - 1)) := step1
    have hyE : (T:ℝ)^(0.999:ℝ) ≤ y := by
      rw [hydef, Real.rpow_le_rpow_left_iff (by exact_mod_cast (by omega : 1 < T))]
      linarith
    rw [hydef]
    linarith [hA60, hyE, hy2, hydef]
  have hev : ∀ᶠ T : ℕ in atTop, 1 ≤ T → ∀ (φ : ℝ → ℝ), IsPulseShape φ →
      ∀ (S : ℝ) (G : GTree Bool), IsGaussProtocol (zf T) S (pulsedSig φ) G →
        Solves19 T (pulsedSig φ) (p T) (q T) G → Real.exp ((T:ℝ)^(1 - epsOf zf T)) ≤ S := by
    filter_upwards [hsum, hcbig, hkey, hεsmall] with T hsumT hcb hkeyT hε
    intro hT1 φ hφ S G hG hSol
    have hTpos : (0:ℝ) < (T:ℝ) := by exact_mod_cast (by omega : 0 < T)
    have hT1R : (1:ℝ) ≤ (T:ℝ) := by exact_mod_cast hT1
    have hLpos : 0 < l1Dist (p T) (q T) := (inv_sq_le T hT1 hK2 (hdist' T hT1)).1
    have hne : p T ≠ q T := by
      intro heq
      rw [heq] at hLpos
      simp [l1Dist] at hLpos
    have hlow := (SqueezeSense.theorem_20 T hT1 (zf T) (hz T) (c T) (hc1 T hT1) (p T) (q T)
      hne (hmm T hT1) φ hφ).1 S G hG hSol
    set e := epsOf zf T with he
    set y := (T:ℝ)^(1 - e) with hydef
    set X := Real.exp y with hXdef
    set E := Real.exp ((T:ℝ)^(0.999:ℝ)) with hEdef
    set A := Real.exp ((-25:ℝ) * (zf T)^2) / 30 * ((T:ℝ) - ((c T : ℝ) - 1)) with hAdef
    set Sig := ∑ r ∈ Finset.range (c T), (T.choose r : ℝ) with hSigdef
    have hSigpos : 0 < Sig := by
      have hc1' : 0 < c T := by have := (hc1 T hT1).1; omega
      rw [hSigdef]
      exact Finset.sum_pos' (fun i _ => by positivity) ⟨0, Finset.mem_range.mpr hc1', by simp⟩
    have hdenpos : 0 < l1Dist (p T) (q T) * Sig := mul_pos hLpos hSigpos
    have hden : l1Dist (p T) (q T) * Sig ≤ 2 * E := by
      have h1 : l1Dist (p T) (q T) ≤ 2 := l1Dist_le_two _ _
      have h2 : Sig ≤ E := hsumT
      have h3 : (0:ℝ) ≤ Sig := le_of_lt hSigpos
      calc l1Dist (p T) (q T) * Sig ≤ 2 * Sig := mul_le_mul_of_nonneg_right h1 h3
        _ ≤ 2 * E := by linarith
    have hXpos : 0 < X := Real.exp_pos _
    have hEpos : 0 < E := Real.exp_pos _
    have hX1 : 1 ≤ X := by
      rw [hXdef]
      exact Real.one_le_exp (by rw [hydef]; exact Real.rpow_nonneg (le_of_lt hTpos) _)
    have hX100 : 100 * X * E ≤ Real.exp A := by
      have h1 : Real.exp ((T:ℝ)^(1-e) + (T:ℝ)^(0.999:ℝ) + 60) = X * E * Real.exp 60 := by
        rw [Real.exp_add, Real.exp_add, ← hydef, ← hEdef, ← hXdef]
      calc 100 * X * E = 100 * (X * E) := by ring
        _ ≤ Real.exp 60 * (X * E) := by
            apply mul_le_mul_of_nonneg_right exp60_big (le_of_lt (mul_pos hXpos hEpos))
        _ = Real.exp 60 * X * E := by ring
        _ = Real.exp ((T:ℝ)^(1-e) + (T:ℝ)^(0.999:ℝ) + 60) := by rw [h1]; ring
        _ ≤ Real.exp A := Real.exp_le_exp.mpr (by rw [hAdef]; exact hkeyT)
    have hstep1 : X * (3 * (l1Dist (p T) (q T) * Sig)) ≤ 6 * (X * E) := by
      have h1 : 3 * (l1Dist (p T) (q T) * Sig) ≤ 6 * E := by linarith [hden]
      calc X * (3 * (l1Dist (p T) (q T) * Sig)) ≤ X * (6 * E) :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt hXpos)
        _ = 6 * (X * E) := by ring
    have hstep2 : 6 * (X * E) ≤ (T:ℝ) * E * (200 * X - 6) := by
      have h2 : (0:ℝ) ≤ 200 * X - 6 := by linarith
      have h1 : 6 * X ≤ (T:ℝ) * (200 * X - 6) := by
        calc 6 * X ≤ 200 * X - 6 := by linarith
          _ = 1 * (200 * X - 6) := by ring
          _ ≤ (T:ℝ) * (200 * X - 6) := mul_le_mul_of_nonneg_right hT1R h2
      calc 6 * (X * E) = (6 * X) * E := by ring
        _ ≤ ((T:ℝ) * (200 * X - 6)) * E := mul_le_mul_of_nonneg_right h1 (le_of_lt hEpos)
        _ = (T:ℝ) * E * (200 * X - 6) := by ring
    have hstep3 : (T:ℝ) * E * (200 * X - 6)
        ≤ (T:ℝ) * (2 * Real.exp A - 3 * (l1Dist (p T) (q T) * Sig)) := by
      have h1 : E * (200 * X - 6) ≤ 2 * Real.exp A - 3 * (l1Dist (p T) (q T) * Sig) := by
        have h2 : 3 * (l1Dist (p T) (q T) * Sig) ≤ 6 * E := by linarith [hden]
        have h3 : 200 * X * E ≤ 2 * Real.exp A := by linarith [hX100]
        have h4 : E * (200 * X - 6) = 200 * X * E - 6 * E := by ring
        linarith [h2, h3, h4]
      calc (T:ℝ) * E * (200 * X - 6) = (T:ℝ) * (E * (200 * X - 6)) := by ring
        _ ≤ (T:ℝ) * (2 * Real.exp A - 3 * (l1Dist (p T) (q T) * Sig)) :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt hTpos)
    have hcombined : X * (3 * (l1Dist (p T) (q T) * Sig))
        ≤ (T:ℝ) * (2 * Real.exp A - 3 * (l1Dist (p T) (q T) * Sig)) :=
      le_trans hstep1 (le_trans hstep2 hstep3)
    have hgoal : X ≤ (T:ℝ) * (2/3 * Real.exp A / (l1Dist (p T) (q T) * Sig) - 1) := by
      have hEq : (T:ℝ) * (2/3 * Real.exp A / (l1Dist (p T) (q T) * Sig) - 1)
          = ((T:ℝ) * (2 * Real.exp A - 3 * (l1Dist (p T) (q T) * Sig)))
            / (3 * (l1Dist (p T) (q T) * Sig)) := by
        field_simp
      rw [hEq, le_div_iff₀ (by positivity)]
      linarith [hcombined]
    exact le_trans hgoal hlow
  exact eventually_atTop.mp hev




lemma log_three_two_pow_le (T : ℕ) (hT : 1 ≤ T) :
    Real.log (3 * (2 : ℝ) ^ T) ≤ 3 * (T : ℝ) := by
  have h3 : Real.log 3 ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  have h2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [Real.log_mul (by norm_num : (3:ℝ) ≠ 0) (by positivity : ((2:ℝ) ^ T) ≠ 0), Real.log_pow]
  have hT1 : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hc : ((T:ℕ):ℝ) = (T:ℝ) := rfl
  nlinarith

lemma dir1_lp (zf : ℕ → ℝ) (hz : ∀ T, 1 ≤ zf T)
    (h : Tendsto (fun T : ℕ => zf T / Real.sqrt (Real.log T)) atTop atTop) :
    ∃ (k : ℕ) (C : ℝ), ∀ T : ℕ, 1 ≤ T → ∀ (φ : ℝ → ℝ), IsPulseShape φ →
      ∃ (S : ℝ) (G : GTree (Fin T → Bool)), IsGaussProtocol (zf T) S (pulsedSig φ) G ∧
        Solves14 T (pulsedSig φ) G ∧ S ≤ C * (T : ℝ) ^ k := by
  have hev : ∀ᶠ T : ℕ in atTop, (4:ℝ) ≤ zf T / Real.sqrt (Real.log T) :=
    h.eventually (eventually_ge_atTop 4)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hev
  set T₂ : ℕ := max T₁ 2 with hT₂
  set B : ℝ := (T₂ : ℝ) * (24 * (T₂ : ℝ) * Real.exp (4 * (T₂ : ℝ)) + 1) with hB
  refine ⟨2, max (24 * Real.exp 1 + 1) (B + 1), ?_⟩
  intro T hT φ hφ
  have hTpos : (0:ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hT1R : (1:ℝ) ≤ (T:ℝ) := by exact_mod_cast hT
  obtain ⟨G, hG, hSol⟩ := (SqueezeSense.theorem_15).1 T hT (zf T) (hz T) φ hφ |>.2
  refine ⟨(T:ℝ) * ⌈8 * Real.log (3 * 2 ^ T) * Real.exp (4 * Real.exp (-(zf T) ^ 2 / 4) * T)⌉₊, G, hG, hSol, ?_⟩
  set x : ℝ := 8 * Real.log (3 * 2 ^ T) * Real.exp (4 * Real.exp (-(zf T) ^ 2 / 4) * T) with hx
  have hlog3 : 0 ≤ Real.log (3 * 2 ^ T) := by
    apply Real.log_nonneg
    have h2T : (1:ℝ) ≤ 2 ^ T := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
    nlinarith
  have hxnn : 0 ≤ x := by rw [hx]; positivity
  have hceil : (⌈x⌉₊ : ℝ) ≤ x + 1 := le_of_lt (Nat.ceil_lt_add_one hxnn)
  have hlogb : Real.log (3 * 2 ^ T) ≤ 3 * (T:ℝ) := log_three_two_pow_le T hT
  have hlogpos : 0 ≤ Real.log (T:ℝ) := Real.log_nonneg hT1R
  by_cases hsmall : T < T₂
  · -- small range `T < T₂`: crude bound
    have hTle : (T:ℝ) ≤ (T₂:ℝ) := by exact_mod_cast le_of_lt hsmall
    have hexp_le : Real.exp (4 * Real.exp (-(zf T) ^ 2 / 4) * T) ≤ Real.exp (4 * (T:ℝ)) := by
      apply Real.exp_le_exp.mpr
      have h1 : Real.exp (-(zf T) ^ 2 / 4) ≤ 1 := by
        rw [← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        nlinarith [sq_nonneg (zf T)]
      have hzf1 : (1:ℝ) ≤ zf T := hz T
      nlinarith
    have hxle : x + 1 ≤ 24 * (T₂:ℝ) * Real.exp (4 * (T₂:ℝ)) + 1 := by
      rw [hx]
      have hmono : Real.exp (4 * (T:ℝ)) ≤ Real.exp (4 * (T₂:ℝ)) := Real.exp_le_exp.mpr (by linarith)
      have hlogb' : Real.log (3 * 2 ^ T) ≤ 3 * (T₂:ℝ) := by linarith
      have h2 : 8 * Real.log (3 * 2 ^ T) * Real.exp (4 * Real.exp (-(zf T) ^ 2 / 4) * T)
          ≤ 8 * (3 * (T₂:ℝ)) * Real.exp (4 * (T₂:ℝ)) := by
        apply mul_le_mul (by linarith) (le_trans hexp_le hmono) (by positivity) (by positivity)
      nlinarith
    have hST : (T:ℝ) * (⌈x⌉₊ : ℝ) ≤ B := by
      rw [hB]
      nlinarith [hceil, hxle, hTpos, hTle]
    have h1 : (1:ℝ) ≤ (T:ℝ)^2 := by nlinarith
    have hmax0 : (0:ℝ) ≤ max (24 * Real.exp 1 + 1) (B + 1) :=
      le_trans (by linarith [Real.exp_pos 1]) (le_max_left _ _)
    have h2 : B ≤ max (24 * Real.exp 1 + 1) (B + 1) := le_trans (by linarith) (le_max_right _ _)
    calc (T:ℝ) * (⌈x⌉₊ : ℝ) ≤ B := hST
      _ ≤ max (24 * Real.exp 1 + 1) (B + 1) := h2
      _ = max (24 * Real.exp 1 + 1) (B + 1) * 1 := by ring
      _ ≤ max (24 * Real.exp 1 + 1) (B + 1) * (T:ℝ)^2 := mul_le_mul_of_nonneg_left h1 hmax0
  · -- large range: the exponential factor is at most `e`
    push_neg at hsmall
    have h4 : (4:ℝ) ≤ zf T / Real.sqrt (Real.log T) :=
      hT₁ T (le_trans (Nat.le_max_left T₁ 2) hsmall)
    have h2T : (2:ℝ) ≤ (T:ℝ) := by
      have : 2 ≤ T := le_trans (Nat.le_max_right T₁ 2) hsmall
      exact_mod_cast this
    have hlogpos' : 0 < Real.log (T:ℝ) := Real.log_pos (by linarith)
    have h4' : 4 * Real.sqrt (Real.log T) ≤ zf T := by
      have hsqr : 0 ≤ Real.sqrt (Real.log T) := Real.sqrt_nonneg _
      have hh := mul_le_mul_of_nonneg_right h4 hsqr
      rwa [div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.mpr hlogpos'))] at hh
    have hsq : 16 * Real.log (T:ℝ) ≤ (zf T)^2 := by
      have h4sq : (4 * Real.sqrt (Real.log T))^2 ≤ (zf T)^2 :=
        pow_le_pow_left₀ (by positivity) h4' 2
      calc 16 * Real.log (T:ℝ) = (4 * Real.sqrt (Real.log T))^2 := by
            rw [mul_pow, Real.sq_sqrt (le_of_lt hlogpos')]; norm_num
        _ ≤ (zf T)^2 := h4sq
    have hlogT2 : Real.log 2 ≤ Real.log (T:ℝ) := Real.log_le_log (by norm_num) h2T
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
      norm_num
    have hlog4T : Real.log (4 * T) ≤ (zf T)^2/4 := by
      rw [Real.log_mul (by norm_num : (4:ℝ) ≠ 0) (ne_of_gt hTpos)]
      nlinarith [hsq, hlog4, hlogT2, hlogpos]
    have h4Tpos : (0:ℝ) < 4 * T := by positivity
    have hprod : 4 * Real.exp (-(zf T) ^ 2 / 4) * T ≤ 1 := by
      have h1 : Real.exp (-(zf T) ^ 2 / 4) ≤ Real.exp (-(Real.log (4*T))) := by
        rw [Real.exp_le_exp]; linarith
      calc 4 * Real.exp (-(zf T) ^ 2 / 4) * T = (4*T) * Real.exp (-(zf T) ^ 2 / 4) := by ring
        _ ≤ (4*T) * Real.exp (-(Real.log (4*T))) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 := by
            rw [Real.exp_neg, Real.exp_log h4Tpos]
            field_simp
    have hexp_le : Real.exp (4 * Real.exp (-(zf T) ^ 2 / 4) * T) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr hprod
    have hxe : x ≤ 24 * Real.exp 1 * T := by
      rw [hx]
      have h1 : 8 * Real.log (3 * 2 ^ T) ≤ 24 * (T:ℝ) := by linarith
      calc 8 * Real.log (3 * 2 ^ T) * Real.exp (4 * Real.exp (-(zf T) ^ 2 / 4) * T)
          ≤ (24 * (T:ℝ)) * Real.exp 1 := by
            apply mul_le_mul h1 hexp_le (by positivity) (by positivity)
        _ = 24 * Real.exp 1 * T := by ring
    have hST : (T:ℝ) * (⌈x⌉₊ : ℝ) ≤ (24 * Real.exp 1 + 1) * (T:ℝ)^2 := by
      have h2 : (⌈x⌉₊ : ℝ) ≤ 24 * Real.exp 1 * T + 1 := by linarith
      calc (T:ℝ) * (⌈x⌉₊ : ℝ) ≤ (T:ℝ) * (24 * Real.exp 1 * T + 1) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (24 * Real.exp 1) * (T:ℝ)^2 + T := by ring
        _ ≤ (24 * Real.exp 1 + 1) * (T:ℝ)^2 := by
            have h1 : (T:ℝ) ≤ (T:ℝ)^2 := by nlinarith
            nlinarith
    have hle : (24 * Real.exp 1 + 1) ≤ max (24 * Real.exp 1 + 1) (B + 1) := le_max_left _ _
    calc (T:ℝ) * (⌈x⌉₊ : ℝ) ≤ (24 * Real.exp 1 + 1) * (T:ℝ)^2 := hST
      _ ≤ max (24 * Real.exp 1 + 1) (B + 1) * (T:ℝ)^2 :=
          mul_le_mul_of_nonneg_right hle (by positivity)



/-- The key analytic estimate for the lower bound: `T^{1-ε} ≤ exp(-3 z²) T / 90`. -/
lemma key_lp (zf : ℕ → ℝ) :
    ∀ᶠ T : ℕ in atTop,
      (T:ℝ) ^ (1 - (25 * zf T ^ 2 + 100) / Real.log (T:ℝ)) ≤
        Real.exp (-3 * zf T ^ 2) * (T:ℝ) / 90 := by
  filter_upwards [eventually_ge_atTop 3] with T hT
  have hTpos : (0:ℝ) < (T:ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hlogpos : 0 < Real.log (T:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  set e : ℝ := (25 * zf T ^ 2 + 100) / Real.log (T:ℝ) with he
  have hmul : e * Real.log (T:ℝ) = 25 * zf T ^ 2 + 100 := by
    rw [he]; field_simp
  have hsplit : (T:ℝ) ^ (1 - e) = (T:ℝ) ^ (-e) * (T:ℝ) := by
    rw [show (1:ℝ) - e = -e + 1 by ring, Real.rpow_add hTpos, Real.rpow_one]
  rw [hsplit]
  have hstep : (T:ℝ) ^ (-e) ≤ Real.exp (-3 * zf T ^ 2) / 90 := by
    have h1 : (T:ℝ) ^ (-e) = Real.exp (-(e * Real.log (T:ℝ))) := by
      rw [Real.rpow_def_of_pos hTpos]; ring_nf
    have h2 : Real.exp (-3 * zf T ^ 2) / 90 = Real.exp (-3 * zf T ^ 2 - Real.log 90) := by
      rw [Real.exp_sub, Real.exp_log (by norm_num : (0:ℝ) < 90)]
    have h90 : Real.log 90 ≤ 90 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 90)]
    rw [h1, h2, Real.exp_le_exp]
    nlinarith [hmul, sq_nonneg (zf T)]
  calc (T:ℝ) ^ (-e) * T ≤ (Real.exp (-3 * zf T ^ 2) / 90) * T := by gcongr
    _ = Real.exp (-3 * zf T ^ 2) * T / 90 := by ring

lemma dir2_lp (zf : ℕ → ℝ) (hz : ∀ T, 1 ≤ zf T)
    (h : Tendsto (fun T : ℕ => zf T / Real.sqrt (Real.log T)) atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → 1 ≤ T →
      ∀ (φ : ℝ → ℝ), IsPulseShape φ → ∀ (S : ℝ) (G : GTree (Fin T → Bool)),
        IsGaussProtocol (zf T) S (pulsedSig φ) G → Solves14 T (pulsedSig φ) G →
          Real.exp ((T : ℝ) ^ (1 - ε T)) ≤ S := by
  refine ⟨epsOf zf, epsOf_tendsto zf h, ?_⟩
  have hεsmall : ∀ᶠ T : ℕ in atTop, epsOf zf T ≤ 1/2 :=
    (epsOf_tendsto zf h).eventually (Iic_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  have hbig : ∀ᶠ T : ℕ in atTop, Real.log 6 ≤ Real.exp (-3 * zf T ^ 2) * (T:ℝ) / 90 := by
    filter_upwards [key_lp zf, eventually_ge_atTop 3, eventually_ge_atTop 80000, hεsmall]
      with T hkey h3 hTbig hε
    have hε' : (25 * zf T ^ 2 + 100) / Real.log (T:ℝ) ≤ 1/2 := by
      have h := hε
      simp only [epsOf, show ¬ T < 3 from by omega, if_false] at h
      exact h
    have hT1 : (1:ℝ) < (T:ℝ) := by exact_mod_cast (by omega : 1 < T)
    have hlogpos : 0 < Real.log (T:ℝ) := Real.log_pos hT1
    have hexp1 : (1:ℝ)/2 ≤ 1 - (25 * zf T ^ 2 + 100) / Real.log (T:ℝ) := by linarith
    have hlog6 : Real.log 6 ≤ 3 := by
      rw [show (6:ℝ) = 2*3 by norm_num, Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (3:ℝ) ≠ 0)]
      have h2 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
      have h3 : Real.log 3 ≤ 2 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
      linarith
    have h90 : (90 * Real.log 6)^2 ≤ (T:ℝ) := by
      have h1 : (0:ℝ) ≤ 90 * Real.log 6 := by
        have : (0:ℝ) ≤ Real.log 6 := Real.log_nonneg (by norm_num)
        nlinarith
      have h2 : (90 * Real.log 6)^2 ≤ (270:ℝ)^2 := by nlinarith
      have h3 : (270:ℝ)^2 ≤ (T:ℝ) := by
        have : (80000:ℕ) ≤ T := hTbig
        have : (80000:ℝ) ≤ (T:ℝ) := by exact_mod_cast hTbig
        norm_num; linarith
      linarith
    have hroot : 90 * Real.log 6 ≤ Real.sqrt (T:ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0:ℝ) ≤ 90 * Real.log 6)]
      exact Real.sqrt_le_sqrt h90
    have hpow1 : (T:ℝ) ^ ((1:ℝ)/2) = Real.sqrt (T:ℝ) := (Real.sqrt_eq_rpow (T:ℝ)).symm
    have hpow2 : (T:ℝ)^((1:ℝ)/2) ≤ (T:ℝ)^(1 - (25 * zf T ^ 2 + 100) / Real.log (T:ℝ)) := by
      rw [Real.rpow_le_rpow_left_iff hT1]
      exact hexp1
    calc Real.log 6 ≤ 90 * Real.log 6 := by nlinarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 6)]
      _ ≤ Real.sqrt (T:ℝ) := hroot
      _ = (T:ℝ)^((1:ℝ)/2) := hpow1.symm
      _ ≤ (T:ℝ)^(1 - (25 * zf T ^ 2 + 100) / Real.log (T:ℝ)) := hpow2
      _ ≤ Real.exp (-3 * zf T ^ 2) * (T:ℝ) / 90 := hkey
  have hev : ∀ᶠ T : ℕ in atTop, 1 ≤ T → ∀ (φ : ℝ → ℝ), IsPulseShape φ →
      ∀ (S : ℝ) (G : GTree (Fin T → Bool)),
      IsGaussProtocol (zf T) S (pulsedSig φ) G → Solves14 T (pulsedSig φ) G →
        Real.exp ((T : ℝ) ^ (1 - epsOf zf T)) ≤ S := by
    filter_upwards [key_lp zf, hbig, eventually_ge_atTop 3, eventually_ge_atTop 6]
      with T hkey hA h3 hT6
    intro hT φ hφ S G hG hSol
    have h3' : ¬ T < 3 := by omega
    have hTpos : (0:ℝ) < (T:ℝ) := by exact_mod_cast (by omega : 0 < T)
    have hlow := (SqueezeSense.theorem_15).1 T (by omega) (zf T) (hz T) φ hφ |>.1 S G hG hSol
    simp only [epsOf, h3', if_false]
    set A : ℝ := Real.exp (-3 * zf T ^ 2) * (T:ℝ) / 90 with hAdef
    have hA6 : (6:ℝ) ≤ Real.exp A := by
      rw [← Real.exp_log (by norm_num : (0:ℝ) < 6)]
      exact Real.exp_le_exp.mpr (by rw [hAdef]; exact hA)
    have hT6' : (6:ℝ) ≤ (T:ℝ) := by exact_mod_cast hT6
    have hkey' : (T:ℝ)^(1 - (25 * zf T ^ 2 + 100) / Real.log (T:ℝ)) ≤ A := by
      rw [hAdef]; exact hkey
    have h1 : Real.exp ((T:ℝ) ^ (1 - (25 * zf T ^ 2 + 100) / Real.log (T:ℝ)))
        ≤ (T:ℝ) * ((1/3) * Real.exp A - 1) := by
      have step1 : Real.exp ((T:ℝ) ^ (1 - (25 * zf T ^ 2 + 100) / Real.log (T:ℝ))) ≤ Real.exp A :=
        Real.exp_le_exp.mpr hkey'
      have step2 : Real.exp A / 6 ≤ Real.exp A / 3 - 1 := by nlinarith
      have step3 : Real.exp A ≤ Real.exp A / 6 * (T:ℝ) := by
        rw [show Real.exp A / 6 * (T:ℝ) = Real.exp A * ((T:ℝ)/6) by ring]
        have : (1:ℝ) ≤ (T:ℝ)/6 := by linarith
        nlinarith [Real.exp_pos A]
      nlinarith [step1, step2, step3]
    linarith
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev
  exact ⟨T₀, hT₀⟩


end SqueezeThm1


namespace SqueezeSense.D1HT


/-! ### The exponential factor `exp(4 T exp(-z²/4))` -/

/-- If `z T / √(log T) → ∞` then `4 T exp(-(z T)²/4) ≤ 1` for all large `T`.
Indeed `z T ≥ 4√(log T)` gives `(z T)² ≥ 16 log T`, so
`exp(-(z T)²/4) ≤ exp(-4 log T) = 1/T⁴` and `4T/T⁴ = 4/T³ ≤ 1` for `T ≥ 2`. -/
lemma exp_arg_eventually (z : ℕ → ℝ)
    (h : Tendsto (fun T : ℕ => z T / Real.sqrt (Real.log T)) atTop atTop) :
    ∃ T₁ : ℕ, 1 ≤ T₁ ∧ ∀ T : ℕ, T₁ ≤ T → 4 * (T : ℝ) * Real.exp (-(z T) ^ 2 / 4) ≤ 1 := by
  have hev : ∀ᶠ T : ℕ in atTop, (4 : ℝ) ≤ z T / Real.sqrt (Real.log T) :=
    h.eventually (eventually_atTop.2 ⟨4, fun b hb => hb⟩)
  obtain ⟨T₀, hT₀⟩ :=
    eventually_atTop.1 (hev.and (eventually_atTop.2 ⟨2, fun T hT => hT⟩))
  refine ⟨max T₀ 2, le_trans (by norm_num) (le_max_right _ _), fun T hT => ?_⟩
  obtain ⟨h4, h2⟩ := hT₀ T (le_trans (le_max_left _ _) hT)
  have hT2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast h2
  have hT1 : (1 : ℝ) < (T : ℝ) := by linarith
  have hTpos : (0 : ℝ) < (T : ℝ) := by linarith
  have hlogpos : 0 < Real.log (T : ℝ) := Real.log_pos hT1
  have hsqpos : 0 < Real.sqrt (Real.log (T : ℝ)) := Real.sqrt_pos.2 hlogpos
  have hz4 : 4 * Real.sqrt (Real.log (T : ℝ)) ≤ z T := (le_div_iff₀ hsqpos).1 h4
  have hsqz : (4 * Real.sqrt (Real.log (T : ℝ))) ^ 2 ≤ (z T) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hz4 2
  have hsqq : (Real.sqrt (Real.log (T : ℝ))) ^ 2 = Real.log (T : ℝ) :=
    Real.sq_sqrt (le_of_lt hlogpos)
  have h16 : 16 * Real.log (T : ℝ) ≤ (z T) ^ 2 := by nlinarith [hsqz]
  have hexp1 : Real.exp (-(z T) ^ 2 / 4) ≤ Real.exp (-(4 * Real.log (T : ℝ))) := by
    apply Real.exp_le_exp.2
    linarith
  have hE : Real.exp (-(4 * Real.log (T : ℝ))) = 1 / (T : ℝ) ^ 4 := by
    have h4' : -(4 * Real.log (T : ℝ)) = -(((4 : ℕ) : ℝ) * Real.log (T : ℝ)) := by norm_num
    rw [h4', Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by positivity), inv_eq_one_div]
  rw [hE] at hexp1
  have hT4 : (4 : ℝ) ≤ (T : ℝ) ^ 3 := by
    have h8 : (2 : ℝ) ^ 3 ≤ (T : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hT2 3
    have : (2 : ℝ) ^ 3 = 8 := by norm_num
    linarith
  have hstep : 4 * (T : ℝ) * (1 / (T : ℝ) ^ 4) = 4 / (T : ℝ) ^ 3 := by
    field_simp
  have hgoal : 4 * (T : ℝ) * Real.exp (-(z T) ^ 2 / 4) ≤ 4 / (T : ℝ) ^ 3 := by
    calc 4 * (T : ℝ) * Real.exp (-(z T) ^ 2 / 4) ≤ 4 * (T : ℝ) * (1 / (T : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left hexp1 (by positivity)
      _ = 4 / (T : ℝ) ^ 3 := hstep
  have hfin : 4 / (T : ℝ) ^ 3 ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  linarith

/-- The factor `exp(4 T exp(-(z T)²/4))` is bounded uniformly in `T ≥ 1`: on the eventual range
it is at most `e`, and on the finite initial range at most `exp(4 T₁)`; both are `≤ exp(4 T₁)`
for `T₁ ≥ 1`. -/
lemma expFactor_uniform (z : ℕ → ℝ)
    (h : Tendsto (fun T : ℕ => z T / Real.sqrt (Real.log T)) atTop atTop) :
    ∃ T₁ : ℕ, 1 ≤ T₁ ∧ ∀ T : ℕ, 1 ≤ T →
      Real.exp (4 * (T : ℝ) * Real.exp (-(z T) ^ 2 / 4)) ≤ Real.exp (4 * (T₁ : ℝ)) := by
  obtain ⟨T₁, hT₁pos, hT₁⟩ := exp_arg_eventually z h
  refine ⟨T₁, hT₁pos, fun T hT => ?_⟩
  have hTpos : (0 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (Nat.zero_le T)
  have hT₁pos' : (1 : ℝ) ≤ (T₁ : ℝ) := by exact_mod_cast hT₁pos
  have hexp_le_one : Real.exp (-(z T) ^ 2 / 4) ≤ 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.2
    nlinarith [sq_nonneg (z T)]
  have hx : 4 * (T : ℝ) * Real.exp (-(z T) ^ 2 / 4) ≤ 4 * (T₁ : ℝ) := by
    rcases le_total T₁ T with hle | hle
    · have := hT₁ T hle
      linarith
    · have hTle : (T : ℝ) ≤ (T₁ : ℝ) := by exact_mod_cast hle
      nlinarith
  exact Real.exp_le_exp.2 hx

/-! ### The `l1Dist` lower bound of `Problem2Family` -/

/-- From `1/(K T^a) ≤ L/2` with `K > 0`, `T ≥ 1` (`T : ℕ`) deduce `L > 0` and
`1/L² ≤ K² (T^a)²/4`. -/
lemma inv_sq_le (T : ℕ) (hT : 1 ≤ T) {K a L : ℝ} (hK : 0 < K)
    (h : 1 / (K * (T : ℝ) ^ a) ≤ L / 2) :
    0 < L ∧ 1 / L ^ 2 ≤ K ^ 2 * ((T : ℝ) ^ a) ^ 2 / 4 := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hden : 0 < K * (T : ℝ) ^ a := mul_pos hK (Real.rpow_pos_of_pos hTpos a)
  have h2 : 2 * (1 / (K * (T : ℝ) ^ a)) ≤ L := by
    have : 2 * (L / 2) = L := by ring
    linarith
  rw [mul_one_div] at h2
  have h2pos : 0 < 2 / (K * (T : ℝ) ^ a) := by positivity
  have hLpos : 0 < L := by linarith
  have hsq : (2 / (K * (T : ℝ) ^ a)) ^ 2 ≤ L ^ 2 :=
    pow_le_pow_left₀ (le_of_lt h2pos) h2 2
  have hinv : 1 / L ^ 2 ≤ 1 / ((2 / (K * (T : ℝ) ^ a)) ^ 2) :=
    one_div_le_one_div_of_le (by positivity) hsq
  have heq : 1 / ((2 / (K * (T : ℝ) ^ a)) ^ 2) = K ^ 2 * ((T : ℝ) ^ a) ^ 2 / 4 := by
    field_simp
    ring
  rw [heq] at hinv
  exact ⟨hLpos, hinv⟩

/-! ### D1-HT -/

/-- **D1-HT** (first half of the third conjunct of Theorem 1). If `z_T / √(log T) → ∞` then the
Gaussian protocols of `SqueezeSense.theorem_20` (G3) solving Problem 19 between `p_T` and `q_T`
have sensing time `S ≤ C T^k` with `k = ⌈2a⌉₊ + 2`, where `a` is the exponent in
`Problem2Family`'s lower bound on `‖p_T - q_T‖₁`.

Chain: (G3) gives `S ≤ 12 T exp(4 T e^{-z²/4}) / ‖p-q‖₁²`; `Problem2Family` gives
`1/‖p-q‖₁² ≤ K² (T^a)²/4 ≤ K² T^{k-1}/4`; and `exp(4 T e^{-z²/4})` is bounded uniformly in `T`. -/
theorem d1ht (zf : ℕ → ℝ) (hz : ∀ T, 1 ≤ zf T)
    (h : Tendsto (fun T : ℕ => zf T / Real.sqrt (Real.log T)) atTop atTop)
    (c : ℕ → ℕ) (p q : (T : ℕ) → PMF (Fin T → Bool)) (hfam : Problem2Family c p q) :
    ∃ (k : ℕ) (C : ℝ), ∀ T : ℕ, 1 ≤ T → ∀ (φ : ℝ → ℝ), IsPulseShape φ →
      ∃ (S : ℝ) (G : GTree Bool), IsGaussProtocol (zf T) S (pulsedSig φ) G ∧
        Solves19 T (pulsedSig φ) (p T) (q T) G ∧ S ≤ C * (T : ℝ) ^ k := by
  obtain ⟨hcT, _hcK, hmm, hdist⟩ := hfam
  obtain ⟨K, a, hK, hLK⟩ := hdist
  obtain ⟨T₁, hT₁pos, hEF⟩ := expFactor_uniform zf h
  refine ⟨⌈2 * a⌉₊ + 2, 3 * K ^ 2 * Real.exp (4 * (T₁ : ℝ)), fun T hT φ hφ => ?_⟩
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hLpos : 0 < l1Dist (p T) (q T) := (inv_sq_le T hT hK (hLK T hT)).1
  have hne : p T ≠ q T := by
    intro heq
    rw [heq] at hLpos
    simp [l1Dist] at hLpos
  obtain ⟨S, G, hG1, hG2, hS⟩ :=
    (theorem_20 T hT (zf T) (hz T) (c T) (hcT T hT) (p T) (q T) hne (hmm T hT) φ hφ).2
  refine ⟨S, G, hG1, hG2, ?_⟩
  have hkinv : 1 / l1Dist (p T) (q T) ^ 2 ≤ K ^ 2 * (T : ℝ) ^ (⌈2 * a⌉₊ + 1) / 4 := by
    have h1 := (inv_sq_le T hT hK (hLK T hT)).2
    have hrpow : ((T : ℝ) ^ a) ^ 2 ≤ (T : ℝ) ^ (⌈2 * a⌉₊ + 1) := by
      have h2a : a * 2 ≤ (((⌈2 * a⌉₊ + 1 : ℕ)) : ℝ) := by
        have hc := Nat.le_ceil (2 * a)
        push_cast
        linarith
      rw [← Real.rpow_natCast (T : ℝ) (⌈2 * a⌉₊ + 1), ← Real.rpow_natCast ((T : ℝ) ^ a) 2,
        ← Real.rpow_mul (le_of_lt hTpos)]
      exact Real.rpow_le_rpow_of_exponent_le hT1 h2a
    calc 1 / l1Dist (p T) (q T) ^ 2 ≤ K ^ 2 * ((T : ℝ) ^ a) ^ 2 / 4 := h1
      _ ≤ K ^ 2 * (T : ℝ) ^ (⌈2 * a⌉₊ + 1) / 4 := by gcongr
  have hE := hEF T hT
  have hpk : (T : ℝ) ^ (⌈2 * a⌉₊ + 2) = (T : ℝ) * (T : ℝ) ^ (⌈2 * a⌉₊ + 1) := by
    rw [show ⌈2 * a⌉₊ + 2 = (⌈2 * a⌉₊ + 1) + 1 by omega, pow_succ']
  calc S ≤ 12 * (T : ℝ) * Real.exp (4 * (T : ℝ) * Real.exp (-(zf T) ^ 2 / 4)) /
        l1Dist (p T) (q T) ^ 2 := hS
    _ = 12 * (T : ℝ) * Real.exp (4 * (T : ℝ) * Real.exp (-(zf T) ^ 2 / 4)) *
          (1 / l1Dist (p T) (q T) ^ 2) := by rw [div_eq_mul_one_div]
    _ ≤ 12 * (T : ℝ) * Real.exp (4 * (T : ℝ) * Real.exp (-(zf T) ^ 2 / 4)) *
          (K ^ 2 * (T : ℝ) ^ (⌈2 * a⌉₊ + 1) / 4) := by
        apply mul_le_mul_of_nonneg_left hkinv
        positivity
    _ = 3 * K ^ 2 * ((T : ℝ) * (T : ℝ) ^ (⌈2 * a⌉₊ + 1)) *
          Real.exp (4 * (T : ℝ) * Real.exp (-(zf T) ^ 2 / 4)) := by ring
    _ = 3 * K ^ 2 * (T : ℝ) ^ (⌈2 * a⌉₊ + 2) *
          Real.exp (4 * (T : ℝ) * Real.exp (-(zf T) ^ 2 / 4)) := by rw [hpk]
    _ ≤ 3 * K ^ 2 * (T : ℝ) ^ (⌈2 * a⌉₊ + 2) * Real.exp (4 * (T₁ : ℝ)) := by
        apply mul_le_mul_of_nonneg_left hE
        positivity
    _ = (3 * K ^ 2 * Real.exp (4 * (T₁ : ℝ))) * (T : ℝ) ^ (⌈2 * a⌉₊ + 2) := by ring

/-- The first half of conjunct 3 of `SqueezeSense.theorem_1`, in exactly the syntactic shape in
which it occurs inside the target statement (so it can be fed directly to the assembly). -/
theorem conjunct3_first_half (zf : ℕ → ℝ) (hz : ∀ T, 1 ≤ zf T)
    (c : ℕ → ℕ) (p q : (T : ℕ) → PMF (Fin T → Bool)) (hfam : Problem2Family c p q) :
    (Tendsto (fun T : ℕ => zf T / Real.sqrt (Real.log T)) atTop atTop →
        ∃ (k : ℕ) (C : ℝ), ∀ T : ℕ, 1 ≤ T → ∀ (φ : ℝ → ℝ), IsPulseShape φ →
          ∃ (S : ℝ) (G : GTree Bool), IsGaussProtocol (zf T) S (pulsedSig φ) G ∧
            Solves19 T (pulsedSig φ) (p T) (q T) G ∧ S ≤ C * (T : ℝ) ^ k) := by
  intro h
  exact d1ht zf hz h c p q hfam

/-! ### Integration check

The following `example` reproduces, verbatim, the context of the first half of conjunct 3 of the
target `SqueezeSense.theorem_1` (the `∀ c p q, Problem2Family c p q → (... ∧ ...)` shape) and
discharges that first half with `conjunct3_first_half`. It is here only as a type check that the
statement plugs into the target without any reshaping. -/
example (zf : ℕ → ℝ) (hz : ∀ T, 1 ≤ zf T) :
    ∀ (c : ℕ → ℕ) (p q : (T : ℕ) → PMF (Fin T → Bool)), Problem2Family c p q →
      (Tendsto (fun T : ℕ => zf T / Real.sqrt (Real.log T)) atTop atTop →
          ∃ (k : ℕ) (C : ℝ), ∀ T : ℕ, 1 ≤ T → ∀ (φ : ℝ → ℝ), IsPulseShape φ →
            ∃ (S : ℝ) (G : GTree Bool), IsGaussProtocol (zf T) S (pulsedSig φ) G ∧
              Solves19 T (pulsedSig φ) (p T) (q T) G ∧ S ≤ C * (T : ℝ) ^ k) ∧ True := by
  intro c p q hfam
  exact ⟨conjunct3_first_half zf hz c p q hfam, trivial⟩


end SqueezeSense.D1HT

/-- **Theorem 1**: exponential separations in sensing time-varying signals with a single
squeezed mode.  Assembled from its four parts: the polynomial upper bound and the
`exp (T^(1-o(1)))` lower bound for CV Learning Parity, and the same two bounds for
CV Hypothesis Testing. -/
theorem solution (zf : ℕ → ℝ) (hz : ∀ T, 1 ≤ zf T) :
    (Tendsto (fun T : ℕ => zf T / Real.sqrt (Real.log T)) atTop atTop →
      ∃ (k : ℕ) (C : ℝ), ∀ T : ℕ, 1 ≤ T → ∀ (φ : ℝ → ℝ), IsPulseShape φ →
        ∃ (S : ℝ) (G : GTree (Fin T → Bool)), IsGaussProtocol (zf T) S (pulsedSig φ) G ∧
          Solves14 T (pulsedSig φ) G ∧ S ≤ C * (T : ℝ) ^ k) ∧
    (Tendsto (fun T : ℕ => zf T / Real.sqrt (Real.log T)) atTop (𝓝 0) →
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → 1 ≤ T →
        ∀ (φ : ℝ → ℝ), IsPulseShape φ → ∀ (S : ℝ) (G : GTree (Fin T → Bool)),
          IsGaussProtocol (zf T) S (pulsedSig φ) G → Solves14 T (pulsedSig φ) G →
            Real.exp ((T : ℝ) ^ (1 - ε T)) ≤ S) ∧
    ∀ (c : ℕ → ℕ) (p q : (T : ℕ) → PMF (Fin T → Bool)), Problem2Family c p q →
      (Tendsto (fun T : ℕ => zf T / Real.sqrt (Real.log T)) atTop atTop →
        ∃ (k : ℕ) (C : ℝ), ∀ T : ℕ, 1 ≤ T → ∀ (φ : ℝ → ℝ), IsPulseShape φ →
          ∃ (S : ℝ) (G : GTree Bool), IsGaussProtocol (zf T) S (pulsedSig φ) G ∧
            Solves19 T (pulsedSig φ) (p T) (q T) G ∧ S ≤ C * (T : ℝ) ^ k) ∧
      (Tendsto (fun T : ℕ => zf T / Real.sqrt (Real.log T)) atTop (𝓝 0) →
        ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → 1 ≤ T →
          ∀ (φ : ℝ → ℝ), IsPulseShape φ → ∀ (S : ℝ) (G : GTree Bool),
            IsGaussProtocol (zf T) S (pulsedSig φ) G → Solves19 T (pulsedSig φ) (p T) (q T) G →
              Real.exp ((T : ℝ) ^ (1 - ε T)) ≤ S) := by
  refine ⟨?_, ?_, ?_⟩
  · exact SqueezeThm1.dir1_lp zf hz
  · exact SqueezeThm1.dir2_lp zf hz
  · intro c p q hfam
    exact ⟨fun h => SqueezeSense.D1HT.d1ht zf hz h c p q hfam,
      fun h => SqueezeThm1.dir2_ht zf hz c p q hfam h⟩
