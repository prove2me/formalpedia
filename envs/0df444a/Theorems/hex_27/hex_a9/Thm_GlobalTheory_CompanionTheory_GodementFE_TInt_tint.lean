-- Prove2me | Theorems.hex_27.hex_a9.Thm_GlobalTheory_CompanionTheory_GodementFE_TInt_tint
-- name    : GlobalTheory.CompanionTheory.GodementFE.TInt.tint
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:31:36.841515+00:00
-- url     : https://prove2.me/theorems/27a9b22e-5a08-50eb-977f-8c3b23ac21f7
-- title:
--   TInt: tint
-- statement:
--   The TInt construction uses the tint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralDecayProductLeRatioPow.lean#L66-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralDecayProductLeRatioPow.lean#L66-L129

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_5b.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralDecayProductLeRatioPow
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementFE GlobalTheory.CompanionTheory.GodementFE.TInt

theorem GlobalTheory.CompanionTheory.GodementFE.TInt.tint : ∀ e : ℝ, 0 < e → e < 2 → ∃ c : ℝ, 0 ≤ c ∧ ∀ A D : ℂ, A ≠ 0 → D ≠ 0 →
    Integrable (fun t : ℂ => (‖t‖ ^ 2)⁻¹ * (dd (t * A) * dd (t * D)⁻¹)) ∧
    ∫ t : ℂ, (‖t‖ ^ 2)⁻¹ * (dd (t * A) * dd (t * D)⁻¹) ≤ c * (‖A‖ / ‖D‖) ^ (-e) := by sorry
