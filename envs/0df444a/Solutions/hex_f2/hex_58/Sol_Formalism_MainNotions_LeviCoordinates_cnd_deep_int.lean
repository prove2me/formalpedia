-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cnd_deep_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T09:50:38.214727+00:00
-- url     : https://prove2.me/submissions/2bb7c2bf-3e2a-4ed6-8f18-78dfde011257

import Definitions.hex_f1.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CNDefs
import Definitions.hex_4f.hex_fb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndTauSLeHalf
import Theorems.hex_a9.hex_fc.Thm_Formalism_MainNotions_BridgeLemma_CData_vol_eq
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (X : CData) (hV : X.FinVol) {Mod : Set X.I.GA} (hM : MeasurableSet Mod)
    (key : ∀ᵐ x ∂X.μ, x ∈ Modᶜ →
      X.I.vol X.μf X.fund * |(X.kerD x).re| ≤ X.Dc * Real.exp (-((X.I.n : ℝ) ^ 2 * (X.I.f : ℝ))))
    {A₁ : ℝ} (hA₁ : 1 ≤ A₁) : X.DeepInt A₁ Mod := by
  have hD : 0 ≤ X.Dc := Nat.cast_nonneg _
  have hE := Real.exp_pos (-((X.I.n : ℝ) ^ 2 * (X.I.f : ℝ)))
  have hfin : X.Dc * Real.exp (-((X.I.n : ℝ) ^ 2 * (X.I.f : ℝ))) ≤
      A₁ * Real.exp (-((X.I.n : ℝ) ^ 2 * (X.I.f : ℝ))) * X.Dc := by
    have : 0 ≤ X.Dc * Real.exp (-((X.I.n : ℝ) ^ 2 * (X.I.f : ℝ))) := mul_nonneg hD hE.le
    nlinarith
  have : IsFiniteMeasure X.μ := ⟨by
    unfold CData.μ
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.2 hV⟩
  have hvol := X.vol_eq
  unfold CData.DeepInt
  refine le_trans ?_ hfin
  by_cases hv0 : X.I.vol X.μf X.fund = 0
  · have hμ0 : X.μ.real (Modᶜ) = 0 := by
      have h1 : X.μ.real (Modᶜ) ≤ X.μ.real Set.univ := measureReal_mono (Set.subset_univ _)
      rw [← hvol, hv0] at h1
      exact le_antisymm h1 measureReal_nonneg
    have hz : X.μ (Modᶜ) = 0 := by
      rcases (measureReal_eq_zero_iff (μ := X.μ) (s := Modᶜ)).1 hμ0 with h
      exact h
    rw [Measure.restrict_eq_zero.2 hz, integral_zero_measure, abs_zero]
    exact mul_nonneg hD hE.le
  · have hvpos : 0 < X.I.vol X.μf X.fund :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hv0)
    have hb : ∀ᵐ x ∂(X.μ.restrict Modᶜ), ‖(X.kerD x).re‖ ≤
        X.Dc * Real.exp (-((X.I.n : ℝ) ^ 2 * (X.I.f : ℝ))) / X.I.vol X.μf X.fund := by
      rw [ae_restrict_iff' hM.compl]
      filter_upwards [key] with x hx hxM
      rw [le_div_iff₀ hvpos, Real.norm_eq_abs, mul_comm]
      exact hx hxM
    have h1 := norm_integral_le_of_norm_le_const hb
    rw [Real.norm_eq_abs] at h1
    refine le_trans h1 ?_
    have h2 : (X.μ.restrict Modᶜ).real Set.univ ≤ X.I.vol X.μf X.fund := by
      rw [hvol, measureReal_restrict_apply_univ]
      exact measureReal_mono (Set.subset_univ _)
    have h3 : 0 ≤ X.Dc * Real.exp (-((X.I.n : ℝ) ^ 2 * (X.I.f : ℝ))) / X.I.vol X.μf X.fund :=
      div_nonneg (mul_nonneg hD hE.le) hvpos.le
    calc _ ≤ X.Dc * Real.exp (-((X.I.n : ℝ) ^ 2 * (X.I.f : ℝ))) / X.I.vol X.μf X.fund * X.I.vol X.μf X.fund :=
          mul_le_mul_of_nonneg_left h2 h3
      _ = _ := by field_simp
end Formalism.MainNotions.LeviCoordinates
