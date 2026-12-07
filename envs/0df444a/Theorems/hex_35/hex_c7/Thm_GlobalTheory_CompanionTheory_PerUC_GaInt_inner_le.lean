-- Prove2me | Theorems.hex_35.hex_c7.Thm_GlobalTheory_CompanionTheory_PerUC_GaInt_inner_le
-- name    : GlobalTheory.CompanionTheory.PerUC.GaInt.inner_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:03:30.063542+00:00
-- url     : https://prove2.me/theorems/35c788db-895a-50aa-a1d4-e89730f3cce4
-- title:
--   Ga Int: inner le
-- statement:
--   The Ga Int construction uses the inner le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralMajorantTorusLtTop.lean#L37-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralMajorantTorusLtTop.lean#L37-L98

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_e2.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantScaled
import Definitions.hex_4a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelUniformBound
import Definitions.hex_34.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantLeSumSwap
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_63.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnits
import Definitions.hex_a0.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Ga
import Definitions.hex_8f.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralMajorantLePowNeg
import Definitions.hex_1e.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralMajorantTorusLtTop
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_CompanionTheory_MajGm_inner_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.CompanionTheory.MajC Ad3.K.LC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerUC GlobalTheory.CompanionTheory.PerUC.GaInt

theorem GlobalTheory.CompanionTheory.PerUC.GaInt.inner_le (σ K : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hK : 0 ≤ K)
    (hker : ∀ T₀ : ℝ, 0 < T₀ → ∫⁻ z : ℂ, ENNReal.ofReal (kern (1 - σ) T₀ z) ≤ ENNReal.ofReal K)
    (u x : ℂ) :
    ∫⁻ v : ℂ, ∫⁻ y : ℂ, ENNReal.ofReal (GlobalTheory.CompanionTheory.PerUC.ga σ 4 ![![u, x], ![v, y]]) ≤
      ENNReal.ofReal (Real.pi * K) * ENNReal.ofReal (kern (2 - 2 * σ) 1 u) *
        ENNReal.ofReal (((1 + ‖x‖) ^ 4)⁻¹) := by sorry
