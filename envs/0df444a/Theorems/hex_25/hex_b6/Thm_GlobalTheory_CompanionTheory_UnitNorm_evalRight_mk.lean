-- Prove2me | Theorems.hex_25.hex_b6.Thm_GlobalTheory_CompanionTheory_UnitNorm_evalRight_mk
-- name    : GlobalTheory.CompanionTheory.UnitNorm.evalRight_mk
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:17:50.396854+00:00
-- url     : https://prove2.me/theorems/25b67960-df11-410a-86f7-db28c57faffe
-- title:
--   Unit Norm: eval Right mk
-- statement:
--   The Unit Norm construction uses the eval Right mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMapIntegralProperty.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMapIntegralProperty.lean#L23-L24

import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_b6.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapIntegralProperty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitNorm
open PositivityTheory.Rg.Tf.Loc
noncomputable section
variable {O O' E : Type} [CommRing O] [CommRing O'] [Algebra O O'] [Field E] [Algebra O E]
  {n : ℕ}

theorem GlobalTheory.CompanionTheory.UnitNorm.evalRight_mk (P : O[X]) (M : Matrix (Fin n) (Fin n) E) (hM : aeval M P = 0) (f : O[X]) :
    evalRight P M hM (AdjoinRoot.mk P f) = aeval M f := by sorry
