-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BigCell.PhdSupp.flat_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:49:21.56937+00:00
-- url     : https://prove2.me/submissions/de3395e9-f3c9-42b3-9ad9-0fe54813f0b1

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_32.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusOne
import Definitions.hex_b9.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhdEqPhk
import Definitions.hex_94.hex_f8.Def_GroundTheory_HeightsAndTheta_Theta_WeilBox
import Definitions.hex_5d.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BigCellKernelBoundedSupport
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_ab.hex_2f.Thm_GroundTheory_Automorphic_FourierWhittaker_IsUSmooth_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GroundTheory.Heights₂.Theta
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BigCell GlobalTheory.CompanionTheory.BigCell.PhdSupp
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.BigCell.PhdSupp
theorem _root_.solution {Φ : Matrix (Fin 2) (Fin 2) F → ℂ} (h : SB2 Φ) :
    flat Φ ∈ schwartzBruhatPi F (Fin 2 × Fin 2) :=
  ⟨h.1.comp_continuous entHomeo.continuous, h.2.comp_homeomorph entHomeo⟩
end GlobalTheory.CompanionTheory.BigCell.PhdSupp
