-- Prove2me | Theorems.hex_43.hex_3b.Thm_GlobalTheory_CompanionTheory_UnitNorm_isUnit_root
-- name    : GlobalTheory.CompanionTheory.UnitNorm.isUnit_root
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:17:56.887384+00:00
-- url     : https://prove2.me/theorems/433b6b20-4c20-5368-ad7b-99e97866bf8d
-- title:
--   Unit Norm: is Unit root
-- statement:
--   The Unit Norm construction uses the is Unit root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMapIntegralProperty.lean#L161-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMapIntegralProperty.lean#L161-L177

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
variable {O : Type} [CommRing O]

theorem GlobalTheory.CompanionTheory.UnitNorm.isUnit_root (P : O[X]) (h0 : IsUnit (P.coeff 0)) : IsUnit (AdjoinRoot.root P) := by sorry
