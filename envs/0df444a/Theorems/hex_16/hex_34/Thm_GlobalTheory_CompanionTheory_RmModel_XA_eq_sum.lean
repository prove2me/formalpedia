-- Prove2me | Theorems.hex_16.hex_34.Thm_GlobalTheory_CompanionTheory_RmModel_XA_eq_sum
-- name    : GlobalTheory.CompanionTheory.RmModel.XA_eq_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:07:56.070008+00:00
-- url     : https://prove2.me/theorems/1634b891-a207-58cb-94e7-5488558bd6a4
-- title:
--   Rm Model: XA eq sum
-- statement:
--   The Rm Model construction uses the XA eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsHighestWeightHermitianDerivation.lean#L67-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsHighestWeightHermitianDerivation.lean#L67-L75

import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_e8.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableCoeffRowAct
import Definitions.hex_59.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasDerivAtMulVec
import Definitions.hex_c7.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LineInverse
import Definitions.hex_19.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeylCharEqGtChar
import Definitions.hex_80.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableUnitary
import Definitions.hex_c1.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandInfinitesimalCharacter
import Definitions.hex_da.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumMemOfStable
import Definitions.hex_aa.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimTranslationRepUnitaryModel
import Definitions.hex_5e.hex_b2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HwIrred
import Definitions.hex_21.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsHighestWeightHermitianDerivation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCountG GlobalTheory.CompanionTheory.RmHol
open PositivityTheory.RgTw (Mat)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RmModel
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RmModel.XA_eq_sum (ν : Fin n → ℤ) (X : Mat n) : XA ν X = ∑ a, ∑ b, X a b • Xu ν a b := by sorry
