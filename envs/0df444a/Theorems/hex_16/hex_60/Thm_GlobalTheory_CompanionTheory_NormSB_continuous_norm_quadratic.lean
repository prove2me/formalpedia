-- Prove2me | Theorems.hex_16.hex_60.Thm_GlobalTheory_CompanionTheory_NormSB_continuous_norm_quadratic
-- name    : GlobalTheory.CompanionTheory.NormSB.continuous_norm_quadratic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:28:25.261784+00:00
-- url     : https://prove2.me/theorems/1660b6da-21e9-542e-8ac0-08cba7af0bfe
-- title:
--   Norm SB: continuous norm quadratic
-- statement:
--   The Norm SB construction uses the continuous norm quadratic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzNormFormPullback.lean#L20-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzNormFormPullback.lean#L20-L30

import Mathlib
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_b8.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzNormFormPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormSB
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [Fact (Module.finrank F E = 2)]

theorem GlobalTheory.CompanionTheory.NormSB.continuous_norm_quadratic : Continuous (fun x : E => Algebra.norm F x) := by sorry
