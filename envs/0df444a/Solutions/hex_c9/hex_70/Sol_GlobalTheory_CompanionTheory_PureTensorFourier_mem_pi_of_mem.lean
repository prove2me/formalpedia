-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PureTensorFourier.mem_pi_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:42:23.78335+00:00
-- url     : https://prove2.me/submissions/16791438-69d1-433d-a7c9-4c24f23ef4ce

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_94.hex_f8.Def_GroundTheory_HeightsAndTheta_Theta_WeilBox
import Definitions.hex_5d.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BigCellKernelBoundedSupport
import Definitions.hex_1f.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureTensorDecompositionLocal
import Definitions.hex_19.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalEquationThirdHypothesis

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PureTensorFourier
open GlobalTheory.CompanionTheory.BigCell.PhdSupp
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.PureTensorFourier
theorem _root_.solution {f : (Fin 2 → F) → ℂ} (h : f ∈ GodementSectionLocal.schwartzBruhat2 F) :
    f ∈ schwartzBruhatPi F (Fin 2) :=
  ⟨h.1, h.2⟩
end GlobalTheory.CompanionTheory.PureTensorFourier
