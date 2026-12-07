-- Prove2me | Theorems.hex_06.hex_72.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_FlR_uni2_mul_uni2_eq_uni2_add
-- name    : GlobalTheory.CompanionTheory.GL2DualWhittakerPair.FlR.uni2_mul_uni2_eq_uni2_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:01:05.093743+00:00
-- url     : https://prove2.me/theorems/06727dd6-78b3-5247-becb-ff1a6d72ec84
-- title:
--   Fl R: uni2 mul uni2 eq uni2 add
-- statement:
--   The Fl R construction uses the uni2 mul uni2 eq uni2 add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RightPartialFourierTwistedIntegral.lean#L179-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RightPartialFourierTwistedIntegral.lean#L179-L182

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_c9.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PartialFourierInversion
import Definitions.hex_cf.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightPartialFourierTwistedIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2DualWhittakerPair GlobalTheory.CompanionTheory.GL2DualWhittakerPair.FlR
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.GL2DualWhittakerPair.FlR.uni2_mul_uni2_eq_uni2_add (t a b d c : F) :
    (uni2 (-t)).val * !![a, b; d, c] = !![a - t * d, b - t * c; d, c] := by sorry
