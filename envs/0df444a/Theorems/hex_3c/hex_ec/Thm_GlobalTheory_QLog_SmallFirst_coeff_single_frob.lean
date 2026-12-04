-- Prove2me | Theorems.hex_3c.hex_ec.Thm_GlobalTheory_QLog_SmallFirst_coeff_single_frob
-- name    : GlobalTheory.QLog.SmallFirst.coeff_single_frob
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:56:26.474612+00:00
-- url     : https://prove2.me/theorems/3cecdc83-bf64-52aa-aae9-a25e50be2523
-- title:
--   Small First: coeff single frob
-- statement:
--   The Small First construction uses the coeff single frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiLogFirstBlockSmallOfFrobenius.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiLogFirstBlockSmallOfFrobenius.lean#L9-L16

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_e5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedInOfQuasiLogarithm
import Definitions.hex_7c.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogFirstBlockSmallOfFrobenius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.SmallFirst

theorem GlobalTheory.QLog.SmallFirst.coeff_single_frob {Q : Type} [CommRing Q] (p : ℕ) (hp : p ≠ 0) (s : Q →+* Q) {d : ℕ}
    (f : MvPowerSeries (Fin d) Q) (i : Fin d) :
    coeff (Finsupp.single i p) (frob p s f) = s (lin f i) := by sorry
