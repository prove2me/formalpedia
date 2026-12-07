-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GodementFE.Unif.sup_le_pS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:58:06.331004+00:00
-- url     : https://prove2.me/submissions/f50a4828-0b30-4f57-aeb5-028ea7cfa924

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_f8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierBoundSeminorm
import Theorems.hex_7f.hex_30.Thm_GlobalTheory_CompanionTheory_GodementFE_Unif_seminorm_le_pS
import Theorems.hex_5f.hex_24.Thm_GlobalTheory_CompanionTheory_GodementFE_Unif_pS_nonneg
import Theorems.hex_6d.hex_78.Thm_GroundTheory_LocalField_IsUnramified_sup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementFE GlobalTheory.CompanionTheory.GodementFE.Unif
namespace GlobalTheory.CompanionTheory.GodementFE.Unif
theorem _root_.solution (s : Finset (ℕ × ℕ)) {N : ℕ} (h : ∀ i ∈ s, i.1 ≤ N ∧ i.2 ≤ N) (f : Sp) :
    (s.sup (schwartzSeminormFamily ℝ (Fin 2 → ℂ) ℂ)) f ≤ pS N f :=
  Seminorm.finset_sup_apply_le (pS_nonneg N f) fun i hi =>
    seminorm_le_pS (h i hi).1 (h i hi).2 f
end GlobalTheory.CompanionTheory.GodementFE.Unif
