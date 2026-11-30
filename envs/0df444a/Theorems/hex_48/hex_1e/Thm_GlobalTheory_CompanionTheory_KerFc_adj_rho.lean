-- Prove2me | Theorems.hex_48.hex_1e.Thm_GlobalTheory_CompanionTheory_KerFc_adj_rho
-- name    : GlobalTheory.CompanionTheory.KerFc.adj_rho
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:14:13.854693+00:00
-- url     : https://prove2.me/theorems/481ec188-91c9-49b9-bf18-98e3dd53d8f7
-- title:
--   Ker Fc: adj rho
-- statement:
--   The Ker Fc construction uses the adj rho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelRegularity.lean#L35-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelRegularity.lean#L35-L50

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

theorem GlobalTheory.CompanionTheory.KerFc.adj_rho {n : ℕ} (E : KMod n) [CompleteSpace E.V] (k : Matrix.unitaryGroup (Fin n) ℂ) :
    ContinuousLinearMap.adjoint (E.ρ k⁻¹) = E.ρ k := by sorry
