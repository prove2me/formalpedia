-- Prove2me | solution 1 for GlobalTheory.T.dual_change_of_variables_identities
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:46:37.399139+00:00
-- url     : https://prove2.me/submissions/57d5fd25-2c90-4db4-8172-c2d0935b2651

import Mathlib
import Definitions.hex_7e.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualChangeOfVariablesIdentities
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_d2.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualChangeOfVariablesIdentitiesStatement
import Theorems.hex_0a.hex_ae.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_ChangeVar_main
import Theorems.hex_05.hex_6b.Thm_GlobalTheory_CompanionTheory_KTwoWhittakerSubgroup_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (W₀ : GL (Fin 2) F → ℂ) (h z : GL (Fin 2) F) (s : ℂ), e2r (h * (tinv z⁻¹ * w2 * h)⁻¹) = (z⁻¹ : GL (Fin 2) F).val *ᵥ e1 ∧ dW2 W₀ (h * (tinv z⁻¹ * w2 * h)⁻¹) = W₀ z ∧ mp (GeneralLinearGroup.det (tinv z⁻¹ * w2 * h)) s = mp (GeneralLinearGroup.det z) s * mp (GeneralLinearGroup.det h) s := by
  first | exact @GlobalTheory.CompanionTheory.GL2DualWhittakerPair.ChangeVar.main | exact GlobalTheory.CompanionTheory.GL2DualWhittakerPair.ChangeVar.main | (intros; apply GlobalTheory.CompanionTheory.GL2DualWhittakerPair.ChangeVar.main <;> assumption)
end _root_.GlobalTheory.T
