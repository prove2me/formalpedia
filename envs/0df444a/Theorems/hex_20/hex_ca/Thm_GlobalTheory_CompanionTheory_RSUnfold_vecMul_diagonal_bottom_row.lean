-- Prove2me | Theorems.hex_20.hex_ca.Thm_GlobalTheory_CompanionTheory_RSUnfold_vecMul_diagonal_bottom_row
-- name    : GlobalTheory.CompanionTheory.RSUnfold.vecMul_diagonal_bottom_row
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:12:30.360462+00:00
-- url     : https://prove2.me/theorems/20ca2cbd-9601-5df4-8eb8-ed8cb2d8b832
-- title:
--   RSUnfold: vec Mul diagonal bottom row
-- statement:
--   The RSUnfold construction uses the vec Mul diagonal bottom row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingMirabolicCosetsStatement.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingMirabolicCosetsStatement.lean#L39-L42

import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_96.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingMirabolicCosetsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSUnfold
variable {R : Type*} [CommRing R]

theorem GlobalTheory.CompanionTheory.RSUnfold.vecMul_diagonal_bottom_row (c : R) (a b : Rˣ) :
    ![0, c] ᵥ* ((dg2 a b : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = ![0, c * b] := by sorry
