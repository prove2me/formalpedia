-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GJMeas.continuous_gjdI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:35:56.44849+00:00
-- url     : https://prove2.me/submissions/40dc8ce9-0250-4b56-8d55-2810c9191207

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_32.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusOne
import Definitions.hex_b9.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhdEqPhk
import Definitions.hex_0d.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableGodementJacquetDual
import Theorems.hex_c8.hex_a8.Thm_GlobalTheory_CompanionTheory_GJMeas_continuous_detUnit
import Theorems.hex_d2.hex_ec.Thm_GlobalTheory_CompanionTheory_GJMeas_continuous_mp_det
import Theorems.hex_b6.hex_dd.Thm_GlobalTheory_CompanionTheory_GJMeas_continuous_phd
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GJMeas
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.GJMeas
theorem _root_.solution (ψ : AddChar F Circle) (hψ : Continuous ψ)
    (Φ : Matrix (Fin 2) (Fin 2) F → ℂ) (hΦ : SB2 Φ) (W : GL (Fin 2) F → ℂ) (hW : Continuous W)
    (ω μ : Fˣ →* ℂˣ) (hω : Continuous ω) (hμ : Continuous μ) (s : ℂ) :
    Continuous (gjdI ψ Φ W ω μ s) := by
  have hc : Continuous fun g : GL (Fin 2) F =>
      ((((ω * μ) (GeneralLinearGroup.det g))⁻¹ : ℂˣ) : ℂ) := by
    have hωμ : Continuous (ω * μ : Fˣ →* ℂˣ) := by
      have : ((ω * μ : Fˣ →* ℂˣ) : Fˣ → ℂˣ) = fun a => ω a * μ a := rfl
      rw [this]
      exact hω.mul hμ
    exact Units.continuous_val.comp (continuous_inv.comp (hωμ.comp continuous_detUnit))
  unfold gjdI
  exact (((continuous_phd ψ hψ Φ hΦ).mul hW).mul hc).mul (continuous_mp_det _)
end GlobalTheory.CompanionTheory.GJMeas
