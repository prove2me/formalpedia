-- Prove2me | solution 1 for BatchedFacilityLocation.Nonuniform.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:41:05.378418+00:00
-- url     : https://prove2.me/submissions/d6972f3c-1078-4fd3-90d6-c83bd740dcf4

import Mathlib
import Definitions.hex_fb.hex_9c.Def_BFL_Run
import Theorems.hex_89.hex_fc.Thm_BatchedFacilityLocation_Nonuniform_claim_4_3
import Theorems.hex_2c.hex_13.Thm_BatchedFacilityLocation_Nonuniform_claim_4_4
open MeasureTheory
open scoped ENNReal
open BatchedFacilityLocation.Nonuniform BatchedFacilityLocation.Nonuniform.Lib
theorem solution {S : Type*} [Fintype S] [MetricSpace S] (tb : TieBreak S) (f : S → ℝ)
    (hf : ∀ y, 0 < f y) (I : Instance S) (hI : I.Valid) (c : S) (C : Finset (Fin I.n)) :
    Ex f I (ALGC tb f I C) ≤
      6 * ENNReal.ofReal (connC I.loc c C) +
        2 * Ex f I (fun σ τ U => ∑ i ∈ C, Y tb f I c σ τ U i) := by
  have step : ∀ F x, ∫⁻ u, stepCost tb f F x u ∂(stepLaw f) ≤
      6 * ENNReal.ofReal (dist c x) + 2 * ∫⁻ u, Ystep f c F x u ∂(stepLaw f) := by
    intro F x
    obtain ⟨h1, h2⟩ := claim_4_3 tb f hf F x
    have h3 := claim_4_4 f hf c F x
    calc _ ≤ 2 * ∑ t : Lev f, ENNReal.ofReal (t : ℝ) * pLottery f F x t := h1.trans h2
      _ ≤ 2 * (∫⁻ u, Ystep f c F x u ∂(stepLaw f) + 3 * ENNReal.ofReal (dist c x)) := by
          gcongr
      _ = _ := by ring
  have hi : ∀ i, Ex f I (fun σ τ U => cost tb f I σ τ U i) ≤
      6 * ENNReal.ofReal (dist c (I.loc i)) +
        2 * Ex f I (fun σ τ U => Y tb f I c σ τ U i) := by
    intro i
    have e1 : Ex f I (fun σ τ U => cost tb f I σ τ U i) =
        Ex f I (fun σ τ U =>
          ∫⁻ u, stepCost tb f (Fpre tb f I σ τ U i) (I.loc i) u ∂(stepLaw f)) := by
      simp_rw [cost_eq]
      exact Ex_fresh tb i (fun _ _ F u => stepCost tb f F (I.loc i) u)
        (fun _ _ F => measurable_stepCost tb f F (I.loc i))
    have e2 : Ex f I (fun σ τ U => Y tb f I c σ τ U i) =
        Ex f I (fun σ τ U =>
          ∫⁻ u, Ystep f c (Fpre tb f I σ τ U i) (I.loc i) u ∂(stepLaw f)) :=
      Ex_fresh tb i (fun _ _ F u => Ystep f c F (I.loc i) u)
        (fun _ _ F => measurable_Ystep f c F (I.loc i))
    rw [e1, e2]
    have hm : ∀ σ τ, Measurable (fun U =>
        ∫⁻ u, Ystep f c (Fpre tb f I σ τ U i) (I.loc i) u ∂(stepLaw f)) :=
      fun σ τ => measurable_Fpre_comp tb f I σ τ i
        (fun F _ => ∫⁻ u, Ystep f c F (I.loc i) u ∂(stepLaw f)) (fun _ => measurable_const)
    calc _ ≤ Ex f I (fun σ τ U => 6 * ENNReal.ofReal (dist c (I.loc i)) +
          2 * ∫⁻ u, Ystep f c (Fpre tb f I σ τ U i) (I.loc i) u ∂(stepLaw f)) :=
          Ex_mono (fun σ τ U => step _ _)
      _ = _ := by
          rw [Ex_add (X := fun _ _ _ => 6 * ENNReal.ofReal (dist c (I.loc i)))
              (X' := fun σ τ U =>
                2 * ∫⁻ u, Ystep f c (Fpre tb f I σ τ U i) (I.loc i) u ∂(stepLaw f))
              (fun _ _ => measurable_const),
            Ex_const, Ex_const_mul 2 _ hm]
  calc Ex f I (ALGC tb f I C) = ∑ i ∈ C, Ex f I (fun σ τ U => cost tb f I σ τ U i) := by
        unfold ALGC
        exact Ex_sum C (fun i σ τ U => cost tb f I σ τ U i)
          (fun i σ τ => measurable_cost tb f I σ τ i)
    _ ≤ ∑ i ∈ C, (6 * ENNReal.ofReal (dist c (I.loc i)) +
          2 * Ex f I (fun σ τ U => Y tb f I c σ τ U i)) :=
        Finset.sum_le_sum (fun i _ => hi i)
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Ex_sum C (fun i σ τ U => Y tb f I c σ τ U i) (fun i σ τ => measurable_Y tb f I c σ τ i)]
        congr 2
        unfold connC
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => dist_nonneg)]
