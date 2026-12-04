-- Prove2me | Theorems.hex_12.hex_65.Thm_P2M_GlobalTheory_DevStep_mul_mem_coeffIdeal__10ad2243cfb6
-- name    : P2M_GlobalTheory_DevStep_mul_mem_coeffIdeal__10ad2243cfb6
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:42:38.84165+00:00
-- url     : https://prove2.me/theorems/12658238-d200-5b4a-8390-5aeea4654913
-- title:
--   P2 M Global Theory Dev Step mul mem coeff Ideal  10ad2243cfb6: P2 M Global Theory Dev Step mul mem coeff Ideal  10ad2243cfb6
-- statement:
--   The P2 M Global Theory Dev Step mul mem coeff Ideal  10ad2243cfb6 construction uses the P2 M Global Theory Dev Step mul mem coeff Ideal  10ad2243cfb6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiLogarithmDevissageStepIndependent.lean#L75-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiLogarithmDevissageStepIndependent.lean#L75-L77

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_a0.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmDevissageStepIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.DevStep

theorem P2M_GlobalTheory_DevStep_mul_mem_coeffIdeal__10ad2243cfb6 {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q] {N : Ideal B}
    (r : B) {q : Q} (hq : q ∈ coeffIdeal N) : algebraMap B Q r * q ∈ coeffIdeal N := by sorry

alias «GlobalTheory».«DevStep».«mul_mem_coeffIdeal'» := P2M_GlobalTheory_DevStep_mul_mem_coeffIdeal__10ad2243cfb6
