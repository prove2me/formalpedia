-- Prove2me | Theorems.hex_33.hex_cb.Thm_GlobalTheory_CompanionTheory_HAbsC_iwasawa_height_weyl_mul_inv
-- name    : GlobalTheory.CompanionTheory.HAbsC.iwasawa_height_weyl_mul_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:51:26.70849+00:00
-- url     : https://prove2.me/theorems/33cbaa58-0a9e-53d2-a12e-972e19d7597c
-- title:
--   HAbs C: iwasawa height weyl mul inv
-- statement:
--   The HAbs C construction uses the iwasawa height weyl mul inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsoluteHIntegralComplex.lean#L118-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsoluteHIntegralComplex.lean#L118-L132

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

theorem GlobalTheory.CompanionTheory.HAbsC.iwasawa_height_weyl_mul_inv (κ : M22) (hκ : (Matrix.of κ).det ≠ 0) :
    Yb (w2 * (Matrix.of κ)⁻¹) =
      ‖(Matrix.of κ).det‖ ^ 2 / (‖κ 0 1‖ ^ 2 + ‖κ 1 1‖ ^ 2) ^ 2 := by sorry
