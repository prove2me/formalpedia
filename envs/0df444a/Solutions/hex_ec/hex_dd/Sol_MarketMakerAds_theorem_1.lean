-- Prove2me | solution 1 for MarketMakerAds.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:05:41.982956+00:00
-- url     : https://prove2.me/submissions/8edd3ea5-f8ce-454a-be21-64f960c41d10

import Mathlib
import Definitions.hex_29.hex_f5.Def_MarketMakerAds_riskUtility

open MeasureTheory

open MarketMakerAds

/-- **Theorem 1 (Truthfulness Under Risk Aversion), p.14.**
Cohen, Désir, Korula, Sivan, *Best of Both Worlds Ad Contracts*, SSRN 3088600, Theorem 1, p.14
(restated p.30): "Under the CARA and Mean-variance utility models, the (I + 1)-th price auction
is both universally truthful and truthful in expectation. Let U_truth (resp. U_lie) be the
utility in the auction under truthful reporting (resp. mis-reporting). Then, 1. If U_truth > 0,
then U_truth ≥ U_lie. 2. If U_truth ≤ 0, then U_lie ≤ 0."

A buyer with value `v` reports `b`. Its bid does not move the clearing price `p`, whose law `h`
is induced by the other bidders' behaviour (p.30); it wins iff `p ∈ W` (`W = {p < b}` or
`{p ≤ b}`) and pays `p`. Then:
1. (universal truthfulness) for every realized clearing price `p` (the law `dirac p`), the
   truthful payoff gives at least the utility of the report `b`;
2. (truthfulness in expectation, part 1) if `U_truth > 0` then `U_lie ≤ U_truth`;
3. (part 2) if `U_truth ≤ 0` then `U_lie ≤ 0`.

**Formalization Note** Both models with the paper's range `β ≥ 0`, `α ≥ 0`. The law `h` is any
probability measure on `ℝ` whose negative part has a finite second moment (the paper's `h` is a
density on `[0, ∞)`), and both deterministic tie rules at `p = b` are covered. -/
theorem solution (m : RiskModel) (hm : m.IsNonneg) (h : Measure ℝ) [IsProbabilityMeasure h]
    (hneg : Integrable (fun p => (max (-p) 0) ^ 2) h)
    (v b : ℝ) (W : Set ℝ) (hW₁ : Set.Iio b ⊆ W) (hW₂ : W ⊆ Set.Iic b) :
    let Xt : ℝ → ℝ := fun p => max (v - p) 0
    let Xl : ℝ → ℝ := W.indicator fun p => v - p
    (∀ p : ℝ, riskUtility m (Measure.dirac p) Xl ≤ riskUtility m (Measure.dirac p) Xt) ∧
    (0 < riskUtility m h Xt → riskUtility m h Xl ≤ riskUtility m h Xt) ∧
    (riskUtility m h Xt ≤ 0 → riskUtility m h Xl ≤ 0) := by
      intro Xt Xl
      have hWm : MeasurableSet W := by
        by_cases hb : b ∈ W
        · have : W = Set.Iic b := by
            ext x; constructor
            · exact fun hx => hW₂ hx
            · intro hx
              rcases lt_or_eq_of_le (Set.mem_Iic.mp hx) with h1 | h1
              · exact hW₁ h1
              · rw [h1]; exact hb
          rw [this]; exact measurableSet_Iic
        · have : W = Set.Iio b := by
            ext x; constructor
            · intro hx
              rcases lt_or_eq_of_le (Set.mem_Iic.mp (hW₂ hx)) with h1 | h1
              · exact h1
              · rw [h1] at hx; exact absurd hx hb
            · exact fun hx => hW₁ hx
          rw [this]; exact measurableSet_Iio
      have hXt : ∀ p, Xt p = max (v - p) 0 := fun p => rfl
      have hXl_in : ∀ p, p ∈ W → Xl p = v - p := fun p hp => by simp [Xl, Set.indicator, hp]
      have hXl_out : ∀ p, p ∉ W → Xl p = 0 := fun p hp => by simp [Xl, Set.indicator, hp]
      have hpW : ∀ p, p ∈ W → p ≤ b := fun p hp => hW₂ hp
      have hpnW : ∀ p, p ∉ W → b ≤ p := fun p hp => by
        by_contra hc; push_neg at hc; exact hp (hW₁ hc)
      have hle : ∀ p, Xl p ≤ Xt p := by
        intro p
        by_cases hp : p ∈ W
        · rw [hXl_in p hp, hXt]; exact le_max_left _ _
        · rw [hXl_out p hp, hXt]; exact le_max_right _ _
      have hXt0 : ∀ p, 0 ≤ Xt p := fun p => le_max_right _ _
      have hXtm : Measurable Xt := (measurable_const.sub measurable_id).max measurable_const
      have hXlm : Measurable Xl := (measurable_const.sub measurable_id).indicator hWm
      set K : ℝ := |v| + |b| with hK
      have hKv : v ≤ |v| := le_abs_self v
      have hKv' : -|v| ≤ v := neg_abs_le v
      have hKb : b ≤ |b| := le_abs_self b
      have hKb' : -|b| ≤ b := neg_abs_le b
      have hXlK : ∀ p, -K ≤ Xl p := by
        intro p
        by_cases hp : p ∈ W
        · rw [hXl_in p hp]; have := hpW p hp; linarith
        · rw [hXl_out p hp]; linarith [abs_nonneg v, abs_nonneg b]
      -- part 1
      have part1 : ∀ p : ℝ, riskUtility m (Measure.dirac p) Xl ≤ riskUtility m (Measure.dirac p) Xt := by
        intro p
        cases m with
        | meanVariance β =>
          simp only [riskUtility, integral_dirac, sub_self]
          simpa using hle p
        | cara α =>
          have hα : 0 ≤ α := hm
          simp only [riskUtility, integral_dirac]
          have : α * Xl p ≤ α * Xt p := mul_le_mul_of_nonneg_left (hle p) hα
          have := Real.exp_le_exp.mpr (neg_le_neg this)
          linarith
      -- key
      have key : 0 < riskUtility m h Xl → riskUtility m h Xl ≤ riskUtility m h Xt := by
        intro hpos
        cases m with
        | cara α =>
          have hα : 0 ≤ α := hm
          have hint : ∀ F : ℝ → ℝ, Measurable F → (∀ p, -K ≤ F p) →
              Integrable (fun p => 1 - Real.exp (-(α * F p))) h := by
            intro F hF hFK
            refine Integrable.mono' (integrable_const (1 + Real.exp (α * K))) ?_ (ae_of_all _ ?_)
            · exact (measurable_const.sub (Real.measurable_exp.comp
                ((hF.const_mul α).neg))).aestronglyMeasurable
            · intro p
              rw [Real.norm_eq_abs, abs_le]
              have h1 : 0 < Real.exp (-(α * F p)) := Real.exp_pos _
              have h2 : Real.exp (-(α * F p)) ≤ Real.exp (α * K) := by
                apply Real.exp_le_exp.mpr; nlinarith [hFK p]
              have h3 : 0 < Real.exp (α * K) := Real.exp_pos _
              constructor <;> linarith
          simp only [riskUtility]
          apply integral_mono (hint Xl hXlm hXlK)
            (hint Xt hXtm (fun p => by linarith [hXt0 p, abs_nonneg v, abs_nonneg b]))
          intro p
          have : α * Xl p ≤ α * Xt p := mul_le_mul_of_nonneg_left (hle p) hα
          have := Real.exp_le_exp.mpr (neg_le_neg this)
          simp only
          linarith
        | meanVariance β =>
          have hβ : 0 ≤ β := hm
          set g : ℝ → ℝ := fun p => max (-p) 0 with hg_def
          have hgm : Measurable g := measurable_id.neg.max measurable_const
          have hg0 : ∀ p, 0 ≤ g p := fun p => le_max_right _ _
          have hgp : ∀ p, -p ≤ g p := fun p => le_max_left _ _
          have hg : Integrable g h := by
            refine Integrable.mono' (hneg.add (integrable_const 1)) hgm.aestronglyMeasurable
              (ae_of_all _ ?_)
            intro p
            rw [Real.norm_eq_abs, abs_of_nonneg (hg0 p)]
            show g p ≤ g p ^ 2 + 1
            nlinarith [sq_nonneg (g p - 1)]
          have hint : ∀ F : ℝ → ℝ, Measurable F → ∀ A B : ℝ, (∀ p, |F p| ≤ A + B * g p) →
              Integrable F h ∧ Integrable (fun p => F p ^ 2) h := by
            intro F hF A B hb
            constructor
            · exact Integrable.mono' ((integrable_const A).add (hg.const_mul B))
                hF.aestronglyMeasurable (ae_of_all _ fun p => by
                  rw [Real.norm_eq_abs]; exact hb p)
            · refine Integrable.mono' ((integrable_const (2 * A ^ 2)).add (hneg.const_mul (2 * B ^ 2)))
                (hF.pow_const 2).aestronglyMeasurable (ae_of_all _ fun p => ?_)
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              have h1 := hb p
              have h0 : 0 ≤ |F p| := abs_nonneg _
              have h2 : F p ^ 2 ≤ (A + B * g p) ^ 2 := by
                rw [← sq_abs]; exact pow_le_pow_left₀ h0 h1 2
              show F p ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 * g p ^ 2
              nlinarith [sq_nonneg (A - B * g p)]
          have hvar : ∀ F : ℝ → ℝ, Integrable F h → Integrable (fun p => F p ^ 2) h →
              ∫ p, (F p - ∫ q, F q ∂h) ^ 2 ∂h = ∫ p, F p ^ 2 ∂h - (∫ p, F p ∂h) ^ 2 := by
            intro F hF hF2
            set μF := ∫ q, F q ∂h
            have : (fun p => (F p - μF) ^ 2) = fun p => F p ^ 2 - 2 * μF * F p + μF ^ 2 := by
              ext p; ring
            have hA : Integrable (fun p => F p ^ 2 - 2 * μF * F p) h := hF2.sub (hF.const_mul _)
            have hB : Integrable (fun p => 2 * μF * F p) h := hF.const_mul _
            rw [this, integral_add hA (integrable_const _),
              integral_sub hF2 hB, integral_const_mul, integral_const]
            simp; ring
          have bXt : ∀ p, |Xt p| ≤ K + 1 * g p := by
            intro p
            rw [abs_of_nonneg (hXt0 p), hXt]
            apply max_le
            · linarith [hgp p, abs_nonneg b]
            · linarith [hg0 p, abs_nonneg b, abs_nonneg v]
          have bXl : ∀ p, |Xl p| ≤ K + 1 * g p := by
            intro p
            by_cases hp : p ∈ W
            · rw [hXl_in p hp, abs_le]
              have := hpW p hp
              constructor <;> linarith [hgp p, hg0 p]
            · rw [hXl_out p hp]; simp; linarith [hg0 p, abs_nonneg b, abs_nonneg v]
          obtain ⟨iXt, iXt2⟩ := hint Xt hXtm K 1 bXt
          obtain ⟨iXl, iXl2⟩ := hint Xl hXlm K 1 bXl
          simp only [riskUtility] at hpos ⊢
          rw [hvar Xl iXl iXl2] at hpos ⊢
          rw [hvar Xt iXt iXt2]
          set mt := ∫ p, Xt p ∂h with hmt
          set ml := ∫ p, Xl p ∂h with hml
          set st := ∫ p, Xt p ^ 2 ∂h with hst
          set sl := ∫ p, Xl p ^ 2 ∂h with hsl
          have hmlt : ml ≤ mt := integral_mono iXl iXt hle
          have hmt0 : 0 ≤ mt := integral_nonneg hXt0
          have hsl0 : 0 ≤ sl := integral_nonneg (fun p => sq_nonneg _)
          rcases le_or_gt v b with hvb | hvb
          · -- case 1
            have hpt : ∀ p, Xl p ^ 2 - Xt p ^ 2 = (Xt p - Xl p) ^ 2 := by
              intro p
              by_cases hp : p ∈ W
              · rw [hXl_in p hp, hXt]
                rcases le_total 0 (v - p) with h1 | h1
                · rw [max_eq_left h1]; ring
                · rw [max_eq_right h1]; ring
              · rw [hXl_out p hp, hXt]
                have := hpnW p hp
                rw [max_eq_right (by linarith)]; ring
            set D : ℝ → ℝ := fun p => Xt p - Xl p with hD
            have bD : ∀ p, |D p| ≤ (2 * K) + 2 * g p := by
              intro p
              have := abs_sub (Xt p) (Xl p)
              linarith [bXt p, bXl p]
            obtain ⟨iD, iD2⟩ := hint D (hXtm.sub hXlm) _ _ bD
            have hJ := hvar D iD iD2
            have hJ0 : 0 ≤ ∫ p, (D p - ∫ q, D q ∂h) ^ 2 ∂h := integral_nonneg (fun p => sq_nonneg _)
            have hDi : ∫ p, D p ∂h = mt - ml := integral_sub iXt iXl
            have hD2 : ∫ p, D p ^ 2 ∂h = sl - st := by
              rw [← integral_sub iXl2 iXt2]
              apply integral_congr_ae
              exact ae_of_all _ (fun p => (hpt p).symm)
            rw [hJ, hDi, hD2] at hJ0
            have e1 : 0 ≤ mt - ml := by linarith
            nlinarith [mul_nonneg hβ hJ0, mul_nonneg (mul_nonneg hβ hmt0) e1]
          · -- case 2
            set c := v - b with hc
            have hc0 : 0 < c := by linarith
            have hXl0 : ∀ p, 0 ≤ Xl p := by
              intro p
              by_cases hp : p ∈ W
              · rw [hXl_in p hp]; linarith [hpW p hp]
              · rw [hXl_out p hp]
            have p1 : ∀ p, Xt p ^ 2 - Xl p ^ 2 ≤ c * Xt p - c * Xl p := by
              intro p
              by_cases hp : p ∈ W
              · rw [hXl_in p hp, hXt]
                have := hpW p hp
                rw [max_eq_left (by linarith)]; linarith
              · rw [hXl_out p hp, hXt]
                have := hpnW p hp
                have h1 : 0 ≤ max (v - p) 0 := le_max_right _ _
                have h2 : max (v - p) 0 ≤ c := max_le (by linarith) hc0.le
                nlinarith
            have p2 : ∀ p, c * Xl p ≤ Xl p ^ 2 := by
              intro p
              by_cases hp : p ∈ W
              · rw [hXl_in p hp]
                have := hpW p hp
                nlinarith
              · rw [hXl_out p hp]; simp
            have q1 : st - sl ≤ c * mt - c * ml := by
              have iA : Integrable (fun p => Xt p ^ 2 - Xl p ^ 2) h := iXt2.sub iXl2
              have iB : Integrable (fun p => c * Xt p - c * Xl p) h :=
                (iXt.const_mul c).sub (iXl.const_mul c)
              have := integral_mono iA iB p1
              rwa [integral_sub iXt2 iXl2, integral_sub (iXt.const_mul c) (iXl.const_mul c),
                integral_const_mul, integral_const_mul] at this
            have q2 : c * ml ≤ sl := by
              have iA : Integrable (fun p => c * Xl p) h := iXl.const_mul c
              have := integral_mono iA iXl2 p2
              rwa [integral_const_mul] at this
            have hml0 : 0 ≤ ml := integral_nonneg hXl0
            have hmlpos : 0 < ml := by
              rcases lt_or_eq_of_le hml0 with h1 | h1
              · exact h1
              · rw [← h1] at hpos; nlinarith [mul_nonneg hβ hsl0]
            have r1 : 0 < 1 - β * (c - ml) := by
              have : ml * (1 - β * (c - ml)) > 0 := by nlinarith [mul_le_mul_of_nonneg_left q2 hβ]
              by_contra hh; push_neg at hh
              have : ml * (1 - β * (c - ml)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hml0 hh
              linarith
            have e1 : 0 ≤ mt - ml := by linarith
            nlinarith [mul_nonneg e1 r1.le, mul_nonneg (mul_nonneg hβ hmt0) e1,
              mul_le_mul_of_nonneg_left q1 hβ]
      refine ⟨part1, ?_, ?_⟩
      · intro ht
        by_cases hl : 0 < riskUtility m h Xl
        · exact key hl
        · push_neg at hl; linarith
      · intro ht
        by_contra hl; push_neg at hl
        linarith [key hl]
