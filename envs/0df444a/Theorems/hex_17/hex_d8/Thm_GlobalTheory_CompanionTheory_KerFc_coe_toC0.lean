-- Prove2me | Theorems.hex_17.hex_d8.Thm_GlobalTheory_CompanionTheory_KerFc_coe_toC0
-- name    : GlobalTheory.CompanionTheory.KerFc.coe_toC0
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:03:22.740299+00:00
-- url     : https://prove2.me/theorems/17d8936b-2c7f-5460-8fa2-1489bcb0bbb1
-- title:
--   Ker Fc: coe to C0
-- statement:
--   The Ker Fc construction uses the coe to C0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelRegularity.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelRegularity.lean#L29-L33

import Definitions.hex_8c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorRapid
import Definitions.hex_5f.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RapidFactorizationStatement
import Definitions.hex_da.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EigenvalueAdjointFactsStatement
import Definitions.hex_a2.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelRowExistsStatement
import Definitions.hex_01.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelRowMatrixStatement
import Definitions.hex_b4.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelAdjointSmoothStatement
import Definitions.hex_dd.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftTranslateSobolevStatement
import Definitions.hex_6a.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftTranslateCommutesStatement
import Definitions.hex_cb.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelRowLeftInvariantStatement
import Definitions.hex_33.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelActionFormulaStatement
import Definitions.hex_50.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveRepresentationStatement
import Definitions.hex_91.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveUniquenessStatement
import Definitions.hex_bc.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiResolventIdentityStatement
import Definitions.hex_09.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveIntegralIdentityStatement
import Definitions.hex_18.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelRowSupportStatement
import Definitions.hex_33.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelRegularity
import Theorems.hex_21.hex_3f.Thm_GlobalTheory_CompanionTheory_WaveFc_Asm_coe_toC0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KerFc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem GlobalTheory.CompanionTheory.KerFc.coe_toC0 {f : ℝ → ℂ} (h₁ : Continuous f) (h₂ : Tendsto f (cocompact ℝ) (𝓝 0)) (y : ℝ) : toC0 f y = f y := by sorry
