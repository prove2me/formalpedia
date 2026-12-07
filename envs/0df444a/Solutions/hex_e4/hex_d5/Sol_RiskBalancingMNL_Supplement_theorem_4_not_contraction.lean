-- Prove2me | solution 1 for RiskBalancingMNL.Supplement.theorem_4_not_contraction
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:18:40.851947+00:00
-- url     : https://prove2.me/submissions/e01ed22a-68a4-47d7-86ba-0ebada95889c

import Mathlib
import Definitions.hex_d8.hex_d7.Def_RiskBalancingMNL_Supplement_zeta

open RiskBalancingMNL
open RiskBalancingMNL.Supplement

/-- **Theorem 4 (Contraction Mapping of the Fixed-point Relation) is false as printed**, Li &
Webster, *Optimizing Risk-balancing Return under Discrete Choice Models*, SSRN 3959428 (PDF of
2021-11-14), p.19: "`f(π)` is a contraction mapping on `[0, π°]`", with `f` the fixed-point map
(27) of p.18 and `π°` the profit-maximizing profit.

Refutation: for every asymmetric MNL model with at least one product and every
`λ ∈ (0, λ̄)`, `λ̄ = A/(1 + A)`, `A = Σᵢ e^{âᵢ − b̂ᵢcᵢ}`:
1. `f(0) = 0`;
2. `π° > 0`;
3. there is no `k < 1` with `|f(x) − f(y)| ≤ k|x − y|` for all `x, y ∈ [0, π°]`.

**Formalization Note** The third clause excludes every reading of "contraction mapping" (a
Lipschitz constant below `1`, with or without `f([0, π°]) ⊆ [0, π°]`). The reason is
`f(π)/π → λ̄/λ > 1` as `π → 0⁺`. `π°` is `sSup` of the profit over `ℝⁿ` (`piO`). -/
theorem solution {n : ℕ} [NeZero n] (P : AsymParams n) (lam : ℝ)
    (hlam0 : 0 < lam) (hlam : lam < P.lamBar) :
    fixedPointMap P lam 0 = 0 ∧ 0 < piO P ∧
    ¬ ∃ k : ℝ, k < 1 ∧ ∀ x ∈ Set.Icc 0 (piO P), ∀ y ∈ Set.Icc 0 (piO P),
      |fixedPointMap P lam x - fixedPointMap P lam y| ≤ k * |x - y| := by
        have hb := P.hb
        have hzsum_le : ∀ π θ, 0 ≤ θ → zeta P lam π θ ≤ (π/lam)^2 - θ := by
          intro π θ hθ
          unfold zeta
          have : ∑ i, Real.exp (P.aHat i - P.bHat i * P.c i - 1) / P.bHat i *
            (1 / P.bHat i - Real.sqrt ((1 / P.bHat i) ^ 2 + θ)) *
            Real.exp (-(P.bHat i * (π / lam - Real.sqrt ((1 / P.bHat i) ^ 2 + θ)))) ≤ 0 := by
            apply Finset.sum_nonpos
            intro i _
            have h1 : 0 < Real.exp (P.aHat i - P.bHat i * P.c i - 1) / P.bHat i :=
              div_pos (Real.exp_pos _) (hb i)
            have h2 : 1 / P.bHat i - Real.sqrt ((1 / P.bHat i) ^ 2 + θ) ≤ 0 := by
              have : 1 / P.bHat i ≤ Real.sqrt ((1 / P.bHat i) ^ 2 + θ) :=
                Real.le_sqrt_of_sq_le (by linarith)
              linarith
            have h3 := Real.exp_pos (-(P.bHat i * (π / lam - Real.sqrt ((1 / P.bHat i) ^ 2 + θ))))
            have h4 := mul_nonpos_of_nonneg_of_nonpos h1.le h2
            exact mul_nonpos_of_nonpos_of_nonneg h4 h3.le
          linarith
        have htheta : ∀ π, 0 ≤ thetaOf P lam π ∧ thetaOf P lam π ≤ (π/lam)^2 := by
          intro π
          unfold thetaOf
          split_ifs with h
          · obtain ⟨⟨h0, hz⟩, _⟩ := Classical.choose_spec h
            refine ⟨h0, ?_⟩
            have := hzsum_le π _ h0
            linarith
          · exact ⟨le_rfl, sq_nonneg _⟩
        have hf0 : fixedPointMap P lam 0 = 0 := by
          have h0 : thetaOf P lam 0 = 0 := by
            have := htheta 0
            simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
            linarith [this.1, this.2]
          unfold fixedPointMap
          rw [h0]
          apply Finset.sum_eq_zero
          intro i _
          have : markupPT P lam 0 0 i = 0 := by
            unfold markupPT
            have hbi := hb i
            rw [add_zero, Real.sqrt_sq (by positivity)]
            simp
          rw [this, zero_mul]
        have hbdd : BddAbove (Set.range P.profit) := by
          refine ⟨∑ i, Real.exp (P.aHat i - P.bHat i * P.c i) / P.bHat i, ?_⟩
          rintro _ ⟨m, rfl⟩
          unfold AsymParams.profit AsymParams.share FlagshipMEA.Monopoly.logitShare
          apply Finset.sum_le_sum
          intro i _
          have hS : 1 ≤ (∑ j, P.attraction m j) + 1 := by
            have : 0 ≤ ∑ j, P.attraction m j := Finset.sum_nonneg (fun j _ => (Real.exp_pos _).le)
            linarith
          have hw : 0 < P.attraction m i := Real.exp_pos _
          have hkey : m i * P.attraction m i ≤ Real.exp (P.aHat i - P.bHat i * P.c i) / P.bHat i := by
            rw [le_div_iff₀ (hb i)]
            have hx := Real.add_one_le_exp (P.bHat i * m i)
            have : Real.exp (P.bHat i * m i) * P.attraction m i
                = Real.exp (P.aHat i - P.bHat i * P.c i) := by
              unfold AsymParams.attraction; rw [← Real.exp_add]; ring_nf
            nlinarith
          rw [mul_div_assoc']
          by_cases hneg : m i * P.attraction m i ≤ 0
          · have : m i * P.attraction m i / ((∑ j, P.attraction m j) + 1) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg hneg (by linarith)
            have : 0 ≤ Real.exp (P.aHat i - P.bHat i * P.c i) / P.bHat i :=
              (div_pos (Real.exp_pos _) (hb i)).le
            linarith
          · rw [not_le] at hneg
            calc _ ≤ m i * P.attraction m i := div_le_self hneg.le hS
              _ ≤ _ := hkey
        have hpos : 0 < P.profit (fun _ => 1) := by
          unfold AsymParams.profit AsymParams.share FlagshipMEA.Monopoly.logitShare
          apply Finset.sum_pos
          · intro i _
            have : 0 < P.attraction (fun _ => 1) i := Real.exp_pos _
            have : 0 ≤ ∑ j, P.attraction (fun _ => 1) j :=
              Finset.sum_nonneg (fun j _ => (Real.exp_pos _).le)
            simp only [one_mul]; positivity
          · exact Finset.univ_nonempty
        have hpiO : 0 < piO P := lt_of_lt_of_le hpos (le_csSup hbdd ⟨_, rfl⟩)
        -- main estimate
        set B : ℝ := ∑ j, P.bHat j with hBdef
        have hBpos : 0 < B := Finset.sum_pos (fun j _ => hb j) Finset.univ_nonempty
        set E : ℝ → ℝ := fun t => ∑ i, Real.exp (P.aHat i - P.bHat i * P.c i - P.bHat i * t) with hEdef
        set φ : ℝ → ℝ := fun t => (1 - B * t / 2) * (E t / (E t + 1)) with hφdef
        have hEnn : ∀ t, 0 ≤ E t := fun t => Finset.sum_nonneg (fun j _ => (Real.exp_pos _).le)
        have hmain : ∀ t : ℝ, 0 < t → t * B < 2 → t * φ t ≤ fixedPointMap P lam (lam * t) := by
          intro t ht htB
          have hπ : lam * t / lam = t := by field_simp
          obtain ⟨hθ0, hθ1⟩ := htheta (lam * t)
          rw [hπ] at hθ1
          unfold fixedPointMap
          set θ := thetaOf P lam (lam * t) with hθdef
          set m := markupPT P lam (lam * t) θ with hmdef
          have hm_le : ∀ i, m i ≤ t := by
            intro i
            simp only [hmdef, markupPT, hπ]
            have : 1 / P.bHat i ≤ Real.sqrt ((1 / P.bHat i) ^ 2 + θ) :=
              Real.le_sqrt_of_sq_le (by linarith)
            linarith
          have hm_ge : ∀ i, t - B * t^2 / 2 ≤ m i := by
            intro i
            simp only [hmdef, markupPT, hπ]
            have hbi := hb i
            have hbB : P.bHat i ≤ B :=
              Finset.single_le_sum (fun j _ => (hb j).le) (Finset.mem_univ i)
            have hy : 0 ≤ 1 / P.bHat i + P.bHat i * θ / 2 := by positivity
            have hsq : (1 / P.bHat i + P.bHat i * θ / 2) ^ 2
                = (1 / P.bHat i) ^ 2 + θ + (P.bHat i * θ / 2) ^ 2 := by
              field_simp; ring
            have : Real.sqrt ((1 / P.bHat i) ^ 2 + θ) ≤ 1 / P.bHat i + P.bHat i * θ / 2 := by
              rw [Real.sqrt_le_left hy, hsq]
              nlinarith [sq_nonneg (P.bHat i * θ / 2)]
            have : P.bHat i * θ ≤ B * t^2 := mul_le_mul hbB hθ1 hθ0 (by linarith)
            linarith
          set S : ℝ := ∑ j, P.attraction m j with hSdef
          have hSnn : 0 ≤ S := Finset.sum_nonneg (fun j _ => (Real.exp_pos _).le)
          have hshare : ∀ i, P.share m i = P.attraction m i / (S + 1) := fun i => rfl
          have hsum_share : ∑ i, P.share m i = S / (S + 1) := by
            simp only [hshare]; rw [← Finset.sum_div]
          have hES : E t ≤ S := by
            apply Finset.sum_le_sum
            intro i _
            unfold AsymParams.attraction
            apply Real.exp_le_exp.mpr
            have := mul_le_mul_of_nonneg_left (hm_le i) (hb i).le
            linarith
          have hc : 0 ≤ t - B * t ^ 2 / 2 := by nlinarith
          have h1 : ∑ i, (t - B * t ^ 2 / 2) * P.share m i ≤ ∑ i, m i * P.share m i := by
            apply Finset.sum_le_sum
            intro i _
            have : 0 ≤ P.share m i := by
              rw [hshare]; exact div_nonneg (Real.exp_pos _).le (by linarith)
            exact mul_le_mul_of_nonneg_right (hm_ge i) this
          rw [← Finset.mul_sum, hsum_share] at h1
          have h2 : E t / (E t + 1) ≤ S / (S + 1) := by
            have := hEnn t
            rw [div_le_div_iff₀ (by linarith) (by linarith)]
            nlinarith
          have h3 : t * φ t = (t - B * t ^ 2 / 2) * (E t / (E t + 1)) := by
            simp only [hφdef]; ring
          rw [h3]
          calc _ ≤ (t - B * t ^ 2 / 2) * (S / (S + 1)) := mul_le_mul_of_nonneg_left h2 hc
            _ ≤ _ := h1
        have hφ0 : φ 0 = P.lamBar := by
          simp only [hφdef, hEdef, AsymParams.lamBar, AsymParams.zeroMarkupMass, mul_zero, sub_zero,
            one_mul, zero_div]
          rw [add_comm (1:ℝ)]
        have hEc : Continuous E := by
          simp only [hEdef]; fun_prop
        have hφc : ContinuousAt φ 0 := by
          simp only [hφdef]
          apply ContinuousAt.mul (by fun_prop)
          exact ContinuousAt.div hEc.continuousAt (by fun_prop) (by linarith [hEnn 0])
        have hev1 : ∀ᶠ t in nhds (0:ℝ), lam < φ t := by
          have := hφc.tendsto
          rw [hφ0] at this
          exact this.eventually_const_lt hlam
        have hev2 : ∀ᶠ t in nhds (0:ℝ), t * B < 2 := by
          have : Filter.Tendsto (fun t : ℝ => t * B) (nhds 0) (nhds (0 * B)) :=
            (continuous_id.mul continuous_const).continuousAt.tendsto
          rw [zero_mul] at this
          exact this.eventually_lt_const (by norm_num)
        have hev3 : ∀ᶠ t in nhds (0:ℝ), lam * t < piO P := by
          have : Filter.Tendsto (fun t : ℝ => lam * t) (nhds 0) (nhds (lam * 0)) :=
            (continuous_const.mul continuous_id).continuousAt.tendsto
          rw [mul_zero] at this
          exact this.eventually_lt_const hpiO
        have hev : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0),
            0 < t ∧ lam < φ t ∧ t * B < 2 ∧ lam * t < piO P := by
          have h0 : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
          filter_upwards [h0, nhdsWithin_le_nhds hev1, nhdsWithin_le_nhds hev2,
            nhdsWithin_le_nhds hev3] with t a b c d
          exact ⟨a, b, c, d⟩
        obtain ⟨t, ht0, htφ, htB, htpi⟩ := hev.exists
        refine ⟨hf0, hpiO, ?_⟩
        rintro ⟨k, hk, hlip⟩
        have hlt : 0 < lam * t := mul_pos hlam0 ht0
        have hx : lam * t ∈ Set.Icc 0 (piO P) := ⟨hlt.le, htpi.le⟩
        have hl := hlip (lam * t) hx 0 ⟨le_rfl, hpiO.le⟩
        rw [hf0, sub_zero, sub_zero, abs_of_pos hlt] at hl
        have h1 := hmain t ht0 htB
        have h2 := le_abs_self (fixedPointMap P lam (lam * t))
        have h3 : lam * t < t * φ t := by
          rw [mul_comm lam]; exact mul_lt_mul_of_pos_left htφ ht0
        have h4 : k * (lam * t) < lam * t := by nlinarith
        linarith
