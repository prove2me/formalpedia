-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnifAlpha.liB_mem_typeSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T21:33:43.446692+00:00
-- url     : https://prove2.me/submissions/5e28518b-32d2-45f6-91fa-32c1409922a4

import Mathlib
import Definitions.hex_4f.hex_79.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_CuspInvariantsFinite_CuspInvFin
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_6c.hex_a0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsHeight
import Definitions.hex_a0.hex_0f.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DecayUniform
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_16.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmMemArchSmooth
import Definitions.hex_9a.hex_34.Def_Development_AutomorphicSpectrum_Proofs_HermitianForms_CasOfCapelliVec
import Definitions.hex_76.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmegaOpCommLiB
import Definitions.hex_c5.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchLieDerivativeExists
import Definitions.hex_d0.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactSpanFiniteDimStable
import Definitions.hex_dc.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmegaOperatorEqCasimirSum
import Definitions.hex_ef.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasimirMemCenterEnveloping
import Definitions.hex_dc.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMonicAevalMemOfLeSup
import Definitions.hex_d9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AveragePreservesKFiniteness
import Definitions.hex_af.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicGLHomeomorphInfiniteFinite
import Definitions.hex_9a.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMonicAevalAddOfKill
import Theorems.hex_db.hex_90.Thm_GlobalTheory_CompanionTheory_UnifAlpha_exists_K_curve
import Theorems.hex_98.hex_43.Thm_GlobalTheory_AvgCoeff_coeffSpan_finiteDimensional
import Theorems.hex_81.hex_ce.Thm_GlobalTheory_AvgCoeff_coeffSpan_mulRight
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField GlobalTheory.CuspRep GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction MeasureTheory PositivityTheory.Affgl
open scoped NumberField.AdeleRing
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnifAlpha
open AutomorphicForm GlobalTheory.CompanionTheory.ArchSmooth GlobalTheory.CompanionTheory.HCRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CompanionTheory.UnifAlpha
theorem _root_.solution {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ (Kinf E a) W) (Z : (isExpLieAlgebra E a).lieSubalgebra)
    (hZ : Z ∈ archSkew E a) {φ : Sm E a} (hφ : φ ∈ typeSub ρ) : liB Z φ ∈ typeSub ρ := by
  intro g
  obtain ⟨κ, hκ⟩ := exists_K_curve Z hZ
  haveI := GlobalTheory.AvgCoeff.coeffSpan_finiteDimensional ρ
  exact AutomorphicForm.mem_of_hasDerivAt (GlobalTheory.Published.AutFin.coeffSpan ρ)
    (c := fun t k => evK g φ (k * κ t))
    (fun t => GlobalTheory.AvgCoeff.coeffSpan_mulRight ρ (κ t) (hφ g)) (fun k => hκ φ g k)
end GlobalTheory.CompanionTheory.UnifAlpha
