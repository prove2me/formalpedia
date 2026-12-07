-- Prove2me | Theorems.hex_43.hex_08.Thm_GlobalTheory_CompanionTheory_PerUC_GxLe_alg_id
-- name    : GlobalTheory.CompanionTheory.PerUC.GxLe.alg_id
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:12.395084+00:00
-- url     : https://prove2.me/theorems/4308feb9-ab73-5d9f-b5ca-1cb74ccbb198
-- title:
--   Gx Le: alg id
-- statement:
--   The Gx Le construction uses the alg id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MajorantLeConstMulTorus.lean#L128-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MajorantLeConstMulTorus.lean#L128-L131

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_e2.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantScaled
import Definitions.hex_4a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelUniformBound
import Definitions.hex_34.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantLeSumSwap
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_63.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnits
import Definitions.hex_a0.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Ga
import Definitions.hex_17.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantLeConstMulTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerUC GlobalTheory.CompanionTheory.PerUC.GxLe

theorem GlobalTheory.CompanionTheory.PerUC.GxLe.alg_id (a Z P Q L IA IB : ℝ) (ha : a ≠ 0) (hZ : Z ≠ 0) (hP : P ≠ 0) :
    ((a * Z) ^ 3)⁻¹ * (Z / a) * L * Q * (IA * IB) =
      ((a ^ 4)⁻¹ * P) * IA * IB * (Z ^ 2)⁻¹ * (Q / P * L) := by sorry
