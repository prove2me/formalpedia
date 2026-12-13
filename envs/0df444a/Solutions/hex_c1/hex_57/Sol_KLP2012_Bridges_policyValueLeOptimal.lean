-- Prove2me | solution 1 for KLP2012.Bridges.policyValueLeOptimal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:33:27.201985+00:00
-- url     : https://prove2.me/submissions/b6609683-642a-4442-b8bc-641a5fc29f49

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
import Theorems.hex_f3.hex_41.Thm_KLP2012_Bridges_strategyValueRateBound
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical KLP2012
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q δ x : ℝ) (hq : 0<q) (hδ : 0≤δ) (hx : 0≤x)
    (l : ℝ≥0 → Ω → ℝ) (hl : AdmissibleRate X x δ l) :
    strategyValue X q x δ l ≤ optimalValue X q δ x := by
  let e (_ : ℝ) := l
  have he : AdmissibleRateFamily X δ e := fun _ _=>hl
  have upper (s : ℝ → ℝ≥0 → Ω → ℝ) :
      (⨆ (_ : AdmissibleRateFamily X δ s),strategyValue X q x δ (s x))≤δ/q := by
    by_cases hh : AdmissibleRateFamily X δ s
    · haveI : Nonempty (AdmissibleRateFamily X δ s) := ⟨hh⟩
      exact ciSup_le (fun hs=>(KLP2012.Bridges.strategyValueRateBound X q x δ hq (s x) (hs x hx)).2)
    · haveI : IsEmpty (AdmissibleRateFamily X δ s) := ⟨hh⟩
      rw [iSup_of_empty',Real.sSup_empty]
      exact div_nonneg hδ hq.le
  have hB : BddAbove (range fun s : ℝ → ℝ≥0 → Ω → ℝ =>
      ⨆ (_ : AdmissibleRateFamily X δ s),strategyValue X q x δ (s x)) :=
    ⟨δ/q,by rintro _ ⟨s,rfl⟩; exact upper s⟩
  haveI : Nonempty (AdmissibleRateFamily X δ e) := ⟨he⟩
  have hh : strategyValue X q x δ (e x) = ⨆ (_ : AdmissibleRateFamily X δ e),strategyValue X q x δ (e x) := by
    rw [ciSup_const]
  change strategyValue X q x δ (e x)≤_
  rw [hh]
  exact le_ciSup hB e
