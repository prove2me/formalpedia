-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.BdryModel.isRiemannMatrix_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:20:45.462484+00:00
-- url     : https://prove2.me/submissions/93435a0e-8eee-4328-b4de-52fcc9c54463

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_d0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAffineLieBasisBaseChange
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_25.hex_a2.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_NotIsProjOverAffineLine
import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Definitions.hex_c8.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniversalFibreUniformisedTriple
import Definitions.hex_9f.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModuliNonemptyPositiveDimStatement
import Definitions.hex_82.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModelOfIsLieBasis
import Theorems.hex_be.hex_fd.Thm_GlobalTheory_CompanionTheory_Ar_Flat_BdryModel_exists_isVal
import Theorems.hex_b2.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_BdryModel_isRiem_frame
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.BdryModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
variable {Xo : Moduli D l} {σ : KA l →+* ℂ} {n a : ℕ} (C : BdryChart Xo σ n a)
namespace GlobalTheory.CompanionTheory.Ar.Flat.BdryModel
theorem _root_.solution {z : Fin n → ℂ} {H₁ H₂ : Matrix (Fin C.g) (Fin C.g) ℂ} (h₁ : C.IsRiem z H₁)
    (h₂ : C.IsRiem z H₂) : H₁ = H₂ := by
  obtain ⟨v, hv⟩ := exists_isVal C z (fun i => Pi.single i 1)
  have := (isRiem_frame C h₂ v hv (Matrix.of fun i j => Real.pi * H₁ i j)).1
    ((isRiem_frame C h₁ v hv _).2 fun _ _ => rfl)
  ext i j
  exact mul_left_cancel₀ (by exact_mod_cast Real.pi_ne_zero) (this i j)
end GlobalTheory.CompanionTheory.Ar.Flat.BdryModel
