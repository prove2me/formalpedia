-- Prove2me | solution 1 for GlobalTheory.FlagBase.LeviInt.exists_dom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:12:04.499855+00:00
-- url     : https://prove2.me/submissions/3adb0d80-55b0-4366-950c-476f0534a2b7

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_9d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitaryPointsDiscreteFundamentalDomain
import Definitions.hex_9b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryLatticeStabilizerDetRoot
import Definitions.hex_cb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralRpowNegChangeOfVariable
import Definitions.hex_6f.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeftQuotientCovolumeWithDensityDetNormSqStatement
import Definitions.hex_19.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagLeviRealPlacesProductMeasureStatement
import Definitions.hex_92.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamentalStatement
import Definitions.hex_75.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeviFactorIntegralModIntegralPointsLe
import Theorems.hex_f6.hex_fe.Thm_GlobalTheory_FlagBase_LeviInt_measurable_detNorm
import Theorems.hex_c5.hex_29.Thm_GlobalTheory_FlagBase_LeviInt_detNorm_aut_mul
import Theorems.hex_1c.hex_35.Thm_GlobalTheory_FlagBase_LeviInt_haarGL_restrict
import Theorems.hex_b6.hex_8b.Thm_GlobalTheory_DetSlab_measurable_detNorm
import Theorems.hex_d4.hex_1f.Thm_GlobalTheory_FlagMeas_lintegral_rpow_neg_change_of_variable
import Theorems.hex_5d.hex_9b.Thm_GlobalTheory_LatDom_measurable_detNorm
import Theorems.hex_c4.hex_08.Thm_GlobalTheory_T_exists_scalarStable_latticeAutomorphismFundamentalDomain
import Theorems.hex_42.hex_05.Thm_GlobalTheory_T_leftQuotientCovolume_withDensity_detNormSq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open GlobalTheory GlobalTheory.FlagBase GlobalTheory.FlagBase.LeviInt
variable {E : Type} [Field E] [NumberField E] {j : ℕ}
namespace GlobalTheory.FlagBase.LeviInt
theorem _root_.solution (hE : IsTotallyComplex E) (hj : 1 ≤ j) {Λ : Submodule (𝓞 E) (Fin j → E)}
    (hΛ : Submodule.IsLattice E Λ) {N κ : ℝ} (hN : 0 < N) (hκ : 0 < κ) :
    ∃ D : Set (MatInf E j), MeasurableSet D ∧ D ⊆ {g | 0 < detNorm E j g} ∧
      (∀ g, 0 < detNorm E j g → ∃ γ ∈ autGL E j Λ, γ * g ∈ D) ∧
      ∀ G : ℝ → ENNReal, Measurable G → ∫⁻ x in D, G ((detNorm E j x / κ) ^ (-(1 / N))) ∂haarGL E j =
        slabVol E j Λ * ∫⁻ t in Set.Ioi (0 : ℝ), G t * ENNReal.ofReal (N / t) := by
  obtain ⟨D, hDm, hDpos, hDcov, -, hDint⟩ := GlobalTheory.T.exists_scalarStable_latticeAutomorphismFundamentalDomain E hE j Λ hΛ
  refine ⟨D, hDm, hDpos, hDcov, fun G hG => ?_⟩
  have hAm : MeasurableSet {g : MatInf E j | 0 < detNorm E j g} :=
    measurableSet_lt measurable_const measurable_detNorm
  have hF : Measurable fun t : ℝ => G ((t / κ) ^ (-(1 / N))) :=
    hG.comp ((measurable_id.div_const κ).pow_const (-(1 / N)))
  have hGd : Measurable fun x : MatInf E j => G ((detNorm E j x / κ) ^ (-(1 / N))) :=
    hF.comp measurable_detNorm
  have h1 := hDint (fun x => G ((detNorm E j x / κ) ^ (-(1 / N)))) {g | 0 < detNorm E j g}
    (hGd.indicator hAm)
    (fun γ hγ g _ => by beta_reduce; rw [detNorm_aut_mul hE hΛ hγ g])
    hAm (fun _ h => h)
    (fun γ hγ g hg => by
      show 0 < detNorm E j (γ * g)
      rw [detNorm_aut_mul hE hΛ hγ g]
      exact hg)
  rw [haarGL_restrict hj, Set.inter_eq_right.2 hDpos] at h1
  beta_reduce at h1
  rw [← h1]
  have h2 := GlobalTheory.T.leftQuotientCovolume_withDensity_detNormSq E hE j hj Λ hΛ (fun t => G ((t / κ) ^ (-(1 / N)))) hF
  beta_reduce at h2
  rw [h2, GlobalTheory.FlagMeas.lintegral_rpow_neg_change_of_variable N κ hN hκ G hG]
  rfl
end GlobalTheory.FlagBase.LeviInt
