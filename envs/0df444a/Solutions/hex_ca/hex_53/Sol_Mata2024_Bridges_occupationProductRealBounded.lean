-- Prove2me | solution 1 for Mata2024.Bridges.occupationProductRealBounded
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:36:09.244152+00:00
-- url     : https://prove2.me/submissions/eaab640b-475e-48f3-bf2d-5d721054992b

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (α : ℝ) (hα : 0 < α) (Y : ℝ≥0 → Ω → ℝ) (Y' : Ω×ℝ → ℝ)
    (T T' : Ω → WithTop ℝ≥0) (f : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : Measurable f) (hfC : ∀ y, ‖f y‖ ≤ C)
    (hY : Measurable Y')
    (hT : Measurable (fun ω => (T' ω : ℝ≥0∞)))
    (he : ∀ᵐ ω ∂P, (∀ t : ℝ, Y t.toNNReal ω = Y' (ω,t)) ∧ T ω=T' ω) :
    let μ := P.prod (volume.restrict (Ici (0:ℝ)))
    let K (p : Ω×ℝ) :=
      if (p.2.toNNReal : WithTop ℝ≥0) < T' p.1 then
        Real.exp (-α*p.2)*f (Y' p) else 0
    Measurable K ∧ Integrable K μ ∧ (∀ p, ‖K p‖ ≤ Real.exp (-α*p.2)*C) ∧
      occupation P α Y T f = ∫ p, K p ∂μ := by
  dsimp only
  let μ := volume.restrict (Ici (0:ℝ))
  let K (p : Ω×ℝ) := if (p.2.toNNReal : WithTop ℝ≥0) < T' p.1 then
    Real.exp (-α*p.2)*f (Y' p) else 0
  have hTm := hT.comp (measurable_fst : Measurable (Prod.fst : Ω×ℝ → Ω))
  have hτ : Measurable (fun p : Ω×ℝ => (p.2.toNNReal : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp measurable_snd.real_toNNReal
  have hlt : MeasurableSet {p : Ω×ℝ | (p.2.toNNReal : ℝ≥0∞) < (T' p.1 : ℝ≥0∞)} :=
    measurableSet_lt hτ hTm
  have hK : Measurable K := Measurable.ite hlt
    (((measurable_snd.const_mul (-α)).exp).mul (hf.comp hY)) measurable_const
  have hB (p : Ω×ℝ) : ‖K p‖ ≤ Real.exp (-α*p.2)*C := by
    unfold K
    split_ifs
    · rw [norm_mul, Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hfC _) (Real.exp_nonneg _)
    · rw [norm_zero]
      exact mul_nonneg (Real.exp_nonneg _) hC
  have hexp : Integrable (fun t : ℝ => Real.exp (-α*t)) μ :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hα) 0)
  have hBi : Integrable (fun p : Ω×ℝ => Real.exp (-α*p.2)*C) (P.prod μ) :=
    (hexp.mul_const C).comp_snd P
  have hI : Integrable K (P.prod μ) := hBi.mono' hK.aestronglyMeasurable (ae_of_all _ hB)
  refine ⟨hK,hI,hB,?_⟩
  change occupation P α Y T f = ∫ p, K p ∂(P.prod μ)
  rw [integral_prod _ hI]
  unfold occupation
  apply integral_congr_ae
  filter_upwards [he] with ω ho
  apply setIntegral_congr_fun measurableSet_Ici
  intro t _
  change (if (t.toNNReal : WithTop ℝ≥0) < T ω then _ else _) = K (ω,t)
  rw [ho.2,ho.1]
