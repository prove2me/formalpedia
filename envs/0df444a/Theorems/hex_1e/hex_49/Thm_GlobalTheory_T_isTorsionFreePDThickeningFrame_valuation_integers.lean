-- Prove2me | Theorems.hex_1e.hex_49.Thm_GlobalTheory_T_isTorsionFreePDThickeningFrame_valuation_integers
-- name    : GlobalTheory.T.isTorsionFreePDThickeningFrame_valuation_integers
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:45:47.180074+00:00
-- url     : https://prove2.me/theorems/1e49ede6-d4ad-5af7-89a0-f737e3039897
-- title:
--   T: is Torsion Free PDThickening Frame valuation integers
-- statement:
--   The T construction uses the is Torsion Free PDThickening Frame valuation integers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTorsionFreePDThickeningFrameValuationIntegersStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTorsionFreePDThickeningFrameValuationIntegersStatement.lean#L6-L7

import Mathlib
import Definitions.hex_4d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsionFreePDThickeningFrameValuationIntegers
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_b8.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsionFreePDThickeningFrameValuationIntegersStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isTorsionFreePDThickeningFrame_valuation_integers : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O → IsFrame p C (RingHom.id O) := by sorry
