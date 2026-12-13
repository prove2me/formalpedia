-- Prove2me | solution 1 for KLP2012.Bridges.verificationFromShiftedBudget
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:58:45.933011+00:00
-- url     : https://prove2.me/submissions/a090213e-ad7c-4842-b9ce-b582153e6237

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical KLP2012
open scoped Topology NNReal ENNReal _root_.Classical
noncomputable section
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (δ q : ℝ)
    (ell : ℝ → ℝ≥0 → Ω → ℝ) (hEll : AdmissibleRateFamily X δ ell)
    (v : ℝ → ℝ) (hval : ∀ x ≥ (0 : ℝ), strategyValue X q x δ (ell x) = v x)
    (hzero : ContinuousWithinAt v (Ici 0) 0)
    (hcont : ContinuousOn v (Ioi 0))
    (hbudget : ∀ x ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∀ l : ℝ≥0 → Ω → ℝ,
      AdmissibleRate X x δ l → strategyValue X q x δ l ≤ v (x+ε)) :
    ∀ x ≥ (0 : ℝ), v x = optimalValue X q δ x := by
  intro x hx
  have hC : ContinuousWithinAt v (Ioi x) x := by
    rcases hx.eq_or_lt with h | h
    · subst x
      exact hzero.mono Ioi_subset_Ici_self
    · exact ((hcont x h).continuousAt (Ioi_mem_nhds h)).continuousWithinAt
  have hB (e : ℝ → ℝ≥0 → Ω → ℝ) (he : AdmissibleRateFamily X δ e) :
      strategyValue X q x δ (e x) ≤ v x := by
    haveI : NeBot (𝓝[Ioi x] x) := nhdsWithin_Ioi_neBot le_rfl
    apply ge_of_tendsto hC
    filter_upwards [self_mem_nhdsWithin] with y hy
    have h := hbudget x hx (y-x) (sub_pos.mpr (mem_Ioi.mp hy)) (e x) (he x hx)
    have heq : x+(y-x)=y := by ring
    simpa only [heq] using h
  unfold optimalValue
  have hu (e : ℝ → ℝ≥0 → Ω → ℝ) :
      (⨆ (_ : AdmissibleRateFamily X δ e), strategyValue X q x δ (e x)) ≤ v x := by
    by_cases he : AdmissibleRateFamily X δ e
    · haveI : Nonempty (AdmissibleRateFamily X δ e) := ⟨he⟩
      exact ciSup_le (fun h => hB e h)
    · haveI : IsEmpty (AdmissibleRateFamily X δ e) := ⟨he⟩
      rw [iSup_of_empty', Real.sSup_empty]
      have hv : 0 ≤ v x := by
        rw [← hval x hx]
        exact integral_nonneg (fun _ => integral_nonneg (fun _ =>
          mul_nonneg (Real.exp_nonneg _) ((hEll x hx).2.1 _ _).1))
      simpa using hv
  have hbdd : BddAbove (range fun e : ℝ → ℝ≥0 → Ω → ℝ =>
      ⨆ (_ : AdmissibleRateFamily X δ e), strategyValue X q x δ (e x)) :=
    ⟨v x, by rintro _ ⟨e,rfl⟩; exact hu e⟩
  apply le_antisymm _ (ciSup_le hu)
  rw [← hval x hx]
  haveI : Nonempty (AdmissibleRateFamily X δ ell) := ⟨hEll⟩
  calc
    _ = (⨆ (_ : AdmissibleRateFamily X δ ell), strategyValue X q x δ (ell x)) := by
      rw [ciSup_const]
    _ ≤ _ := le_ciSup hbdd ell
