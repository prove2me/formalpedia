-- Prove2me | solution 1 for RefractedLevy2010.Bridges.negativeCompensatedPoissonIntegralPathwise
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:31:04.361842+00:00
-- url     : https://prove2.me/submissions/13adc467-9f23-4882-95bc-23a09773ee4a

import Mathlib
import Definitions.hex_5b.hex_2a.Def_LeanLevy_RandomMeasure_PoissonCompensated
import Theorems.hex_46.hex_ed.Thm_ProbabilityTheory_lintegral_poissonRandomMeasure

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section

theorem solution {Ω E : Type} [MeasurableSpace E] [Nonempty E]
    (K : ℕ → Ω → ℕ) (X : ℕ → ℕ → Ω → E) (ω : Ω)
    (μ : Measure E) [SigmaFinite μ] (f : E → ℝ)
    (hm : Measurable f) (hn : ∀ z, f z ≤ 0) (hi : Integrable f μ)
    (hI : Integrable f (poissonRandomMeasure K X ω)) :
    compensatedPoissonSum K X f μ ω =
      (∫ z,f z ∂poissonRandomMeasure K X ω)-∫ z,f z ∂μ := by
  let M := poissonRandomMeasure K X ω
  let G (z : E) := ENNReal.ofReal (-f z)
  let s (k : ℕ) := ∑ j ∈ Finset.range (K k ω),G (X k j ω)
  have hLm : (∫⁻ z,G z ∂M) = ∑' k,s k := lintegral_poissonRandomMeasure hm.neg.ennreal_ofReal ω
  have hReal : (∫⁻ z,G z ∂M) = ENNReal.ofReal (∫ z, -f z ∂M) :=
    (ofReal_integral_eq_lintegral_ofReal hI.neg (.of_forall fun x => neg_nonneg.mpr (hn x))).symm
  have hFin : (∑' k,s k) ≠ ⊤ := by rw [← hLm,hReal]; exact ENNReal.ofReal_ne_top
  have hPiece (k : ℕ) : pieceSum K X f k ω = -(s k).toReal := by
    have hf (j : ℕ) : G (X k j ω) ≠ ⊤ := ENNReal.ofReal_ne_top
    simp only [pieceSum,s,ENNReal.toReal_sum (fun j _ => hf j),G,
      ENNReal.toReal_ofReal (neg_nonneg.mpr (hn _)),Finset.sum_neg_distrib,neg_neg]
  have hP : HasSum (fun k => pieceSum K X f k ω) (∫ z,f z ∂M) := by
    have H := (ENNReal.hasSum_toReal hFin).neg
    simp_rw [hPiece]
    rw [← ENNReal.tsum_toReal_eq (fun k => ne_top_of_le_ne_top hFin (ENNReal.le_tsum (f := s) k)),← hLm,hReal,ENNReal.toReal_ofReal (integral_nonneg fun z => neg_nonneg.mpr (hn z)),integral_neg,neg_neg] at H
    exact H
  have hU : (⋃ k,prmPiece μ k)=univ := iUnion_prmPiece
  have hPr : HasSum (fun k => ∫ z in prmPiece μ k,f z ∂μ) (∫ z,f z ∂μ) := by
    have H := hasSum_integral_iUnion (fun _ => measurableSet_prmPiece)
      (pairwise_disjoint_prmPiece (m := μ))
      (show IntegrableOn f (⋃ k,prmPiece μ k) μ by simpa only [hU,integrableOn_univ] using hi)
    simpa only [hU,setIntegral_univ] using H
  exact (hP.sub hPr).tsum_eq
