-- Prove2me | Theorems.hex_38.hex_83.Thm_GlobalTheory_CompanionTheory_HAbsC_Hw_eq
-- name    : GlobalTheory.CompanionTheory.HAbsC.Hw_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:52:56.113871+00:00
-- url     : https://prove2.me/theorems/38830677-be9d-547b-83e8-4a1bcd61e17a
-- title:
--   HAbs C: Hw eq
-- statement:
--   The HAbs C construction uses the Hw eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsoluteHIntegralComplex.lean#L86-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsoluteHIntegralComplex.lean#L86-L90

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_63.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnits
import Definitions.hex_9a.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsoluteHIntegralComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HAbsC

theorem GlobalTheory.CompanionTheory.HAbsC.Hw_eq (k : ℕ) (n : ℤ) (s : ℂ) (f : (Fin 2 → ℂ) → ℂ) {v : ℂ} (hv : v ≠ 0) (κ : M22) :
    Hw k n s f v κ = W2 k f (d2 (-v) * (w2 * (Matrix.of κ)⁻¹)) * ph (-n) v *
      ((‖v‖ ^ 2 : ℝ) : ℂ) ^ (-1 / 2 - s) := by sorry
