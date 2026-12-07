-- Prove2me | solution 1 for MarketMakerAds.Supplement.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T00:40:19.330014+00:00
-- url     : https://prove2.me/submissions/88591bb1-0c5e-4051-b8b3-b36228ec9103

import Mathlib
import Definitions.hex_73.hex_af.Def_MarketMakerAds_pStar

open MeasureTheory

namespace MarketMakerAds

namespace Supplement

/-- **Proposition 2 (Market-Maker Price as a Function of Risk), p.19 (proof Appendix E, p.38).**
Cohen, Désir, Korula, Sivan, *Best of Both Worlds Ad Contracts*, SSRN 3088600, Proposition 2, p.19:
"The revenue-optimal Market-Maker price p*_M is an increasing function of the risk aversion
parameter (α in the CARA model and β in the Mean-variance model). Further, in the Mean-variance
model, p*_M is an increasing function of the variance of the auction clearing price (σ²_A)."

`p*_M` is the published closed form (3), `pStar`: `µ_A + β σ²_A` (mean-variance) and
`(1/α) log E[e^{α p}]` (CARA), for the law `h` of the clearing price. Then
1. (mean-variance, in `β`) if `h` has a finite second moment, `β ↦ p*_M` is nondecreasing on
   `β ≥ 0`, and strictly increasing there when `σ²_A > 0`;
2. (CARA, in `α`) if `E[e^{α p}] < ∞` for every `α > 0`, `α ↦ p*_M` is nondecreasing on `α > 0`,
   and strictly increasing there when `h` is not a point mass;
3. (mean-variance, in `σ²_A`) for `β ≥ 0` and two laws with finite second moments and equal means,
   `σ²_A(h₁) ≤ σ²_A(h₂)` gives `p*_M(h₁) ≤ p*_M(h₂)`, strictly when `β > 0` and
   `σ²_A(h₁) < σ²_A(h₂)`.

**Formalization Note** "Increasing" is stated both weakly (what the proof on p.38 shows,
`(p*_M)′(α) ≥ 0`) and strictly under the non-degeneracy that makes it strict, so both readings are
covered. `α = 0` is excluded: (3) divides by `α` (Lean's `1/0 = 0`). "Increasing in σ²_A" compares
laws with the same mean `µ_A`, as (3) is read as a function of `(µ_A, σ²_A)`. -/
theorem proposition_2_p2o_stage3 :
    -- 1. mean-variance: increasing in β
    (∀ (h : Measure ℝ) [IsProbabilityMeasure h], Integrable (fun p => p ^ 2) h →
      MonotoneOn (fun β : ℝ => pStar (.meanVariance β) h) (Set.Ici 0) ∧
      (0 < ∫ p, (p - ∫ q, q ∂h) ^ 2 ∂h →
        StrictMonoOn (fun β : ℝ => pStar (.meanVariance β) h) (Set.Ici 0))) ∧
    -- 2. CARA: increasing in α
    (∀ (h : Measure ℝ) [IsProbabilityMeasure h],
      (∀ α : ℝ, 0 < α → Integrable (fun p => Real.exp (α * p)) h) →
      MonotoneOn (fun α : ℝ => pStar (.cara α) h) (Set.Ioi 0) ∧
      ((∀ x : ℝ, h ≠ Measure.dirac x) →
        StrictMonoOn (fun α : ℝ => pStar (.cara α) h) (Set.Ioi 0))) ∧
    -- 3. mean-variance: increasing in the variance σ²_A
    (∀ β : ℝ, 0 ≤ β → ∀ (h₁ h₂ : Measure ℝ) [IsProbabilityMeasure h₁] [IsProbabilityMeasure h₂],
      Integrable (fun p => p ^ 2) h₁ → Integrable (fun p => p ^ 2) h₂ →
      ∫ p, p ∂h₁ = ∫ p, p ∂h₂ →
      ((∫ p, (p - ∫ q, q ∂h₁) ^ 2 ∂h₁ ≤ ∫ p, (p - ∫ q, q ∂h₂) ^ 2 ∂h₂ →
          pStar (.meanVariance β) h₁ ≤ pStar (.meanVariance β) h₂) ∧
        (0 < β → ∫ p, (p - ∫ q, q ∂h₁) ^ 2 ∂h₁ < ∫ p, (p - ∫ q, q ∂h₂) ^ 2 ∂h₂ →
          pStar (.meanVariance β) h₁ < pStar (.meanVariance β) h₂))) := by
            refine ⟨?_, ?_, ?_⟩
            · intro h _ _
              have hV : 0 ≤ ∫ p, (p - ∫ q, q ∂h) ^ 2 ∂h := integral_nonneg (fun _ => sq_nonneg _)
              refine ⟨?_, ?_⟩
              · intro a _ b _ hab
                simp only [pStar]
                nlinarith
              · intro hpos a _ b _ hab
                simp only [pStar]
                nlinarith
            · intro h _ hint
              have hMpos : ∀ a : ℝ, 0 < a → 0 < ∫ p, Real.exp (a * p) ∂h :=
                fun a ha => integral_exp_pos (hint a ha)
              have key : ∀ a b : ℝ, 0 < a → a < b →
                  (∫ p, Real.exp (a * p) ∂h) ^ (b / a) ≤ ∫ p, Real.exp (b * p) ∂h ∧
                  ((∀ x : ℝ, h ≠ Measure.dirac x) →
                    (∫ p, Real.exp (a * p) ∂h) ^ (b / a) < ∫ p, Real.exp (b * p) ∂h) := by
                intro a b ha hab
                have hb : 0 < b := ha.trans hab
                have hr : 1 < b / a := by rw [one_lt_div ha]; exact hab
                have hcomp : (fun x : ℝ => x ^ (b / a)) ∘ (fun p => Real.exp (a * p))
                    = fun p => Real.exp (b * p) := by
                  funext p
                  simp only [Function.comp]
                  rw [← Real.exp_mul]
                  congr 1
                  field_simp
                have hgi : Integrable ((fun x : ℝ => x ^ (b / a)) ∘ (fun p => Real.exp (a * p))) h := by
                  rw [hcomp]; exact hint b hb
                have hgc : ContinuousOn (fun x : ℝ => x ^ (b / a)) (Set.Ici 0) :=
                  (Real.continuous_rpow_const (by linarith)).continuousOn
                have hfs : ∀ᵐ p ∂h, Real.exp (a * p) ∈ Set.Ici (0:ℝ) :=
                  ae_of_all _ (fun p => le_of_lt (Real.exp_pos _))
                refine ⟨?_, ?_⟩
                · have := (convexOn_rpow hr.le).map_integral_le hgc isClosed_Ici hfs (hint a ha) hgi
                  have hpt : ∀ p : ℝ, Real.exp (a * p) ^ (b / a) = Real.exp (b * p) :=
                    fun p => congrFun hcomp p
                  simp only [hpt] at this
                  exact this
                · intro hnd
                  rcases (strictConvexOn_rpow hr).ae_eq_const_or_map_average_lt hgc isClosed_Ici hfs
                    (hint a ha) hgi with hc | hlt
                  · exfalso
                    set c := ⨍ x, Real.exp (a * x) ∂h
                    apply hnd (Real.log c / a)
                    have hae : (id : ℝ → ℝ) =ᵐ[h] fun _ => Real.log c / a := by
                      filter_upwards [hc] with p hp
                      simp only [Function.const_apply] at hp
                      simp only [id]
                      rw [← hp, Real.log_exp]
                      field_simp
                    rw [← Measure.map_id (μ := h), Measure.map_congr hae, Measure.map_const]
                    simp
                  · simp only [average_eq_integral] at hlt
                    have h2 : ∫ x, ((fun x : ℝ => x ^ (b / a)) ∘ (fun p => Real.exp (a * p))) x ∂h
                        = ∫ p, Real.exp (b * p) ∂h := by rw [hcomp]
                    simp only [Function.comp] at h2
                    rw [h2] at hlt
                    exact hlt
              have conv : ∀ a b : ℝ, 0 < a → a < b →
                  Real.log ((∫ p, Real.exp (a * p) ∂h) ^ (b / a)) = b * ((1 / a) * Real.log (∫ p, Real.exp (a * p) ∂h)) := by
                intro a b ha hab
                rw [Real.log_rpow (hMpos a ha)]
                field_simp
              refine ⟨?_, ?_⟩
              · intro a ha b hb hab
                simp only [pStar]
                rcases hab.lt_or_eq with hab | hab
                · have hb' : (0:ℝ) < b := hb
                  have h1 := Real.log_le_log (Real.rpow_pos_of_pos (hMpos a ha) _) (key a b ha hab).1
                  rw [conv a b ha hab] at h1
                  have : (1 / b) * (b * ((1 / a) * Real.log (∫ p, Real.exp (a * p) ∂h)))
                      ≤ (1 / b) * Real.log (∫ p, Real.exp (b * p) ∂h) :=
                    mul_le_mul_of_nonneg_left h1 (by positivity)
                  rwa [← mul_assoc, one_div_mul_cancel hb'.ne', one_mul] at this
                · rw [hab]
              · intro hnd a ha b hb hab
                simp only [pStar]
                have hb' : (0:ℝ) < b := hb
                have h1 := Real.log_lt_log (Real.rpow_pos_of_pos (hMpos a ha) _) ((key a b ha hab).2 hnd)
                rw [conv a b ha hab] at h1
                have : (1 / b) * (b * ((1 / a) * Real.log (∫ p, Real.exp (a * p) ∂h)))
                    < (1 / b) * Real.log (∫ p, Real.exp (b * p) ∂h) :=
                  mul_lt_mul_of_pos_left h1 (by positivity)
                rwa [← mul_assoc, one_div_mul_cancel hb'.ne', one_mul] at this
            · intro β hβ h₁ h₂ _ _ _ _ hmean
              refine ⟨?_, ?_⟩
              · intro hle
                simp only [pStar]
                linarith [mul_le_mul_of_nonneg_left hle hβ]
              · intro hb hlt
                simp only [pStar]
                linarith [mul_lt_mul_of_pos_left hlt hb]

end Supplement

end MarketMakerAds

theorem solution : type_of% @MarketMakerAds.Supplement.proposition_2_p2o_stage3 := @MarketMakerAds.Supplement.proposition_2_p2o_stage3
