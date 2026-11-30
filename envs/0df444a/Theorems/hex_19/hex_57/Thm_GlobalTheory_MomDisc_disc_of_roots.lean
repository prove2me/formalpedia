-- Prove2me | Theorems.hex_19.hex_57.Thm_GlobalTheory_MomDisc_disc_of_roots
-- name    : GlobalTheory.MomDisc.disc_of_roots
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T22:16:05.460692+00:00
-- url     : https://prove2.me/theorems/1957170c-fc72-5f8c-80c4-4310d4dc1957
-- title:
--   Mom Disc: disc of roots
-- statement:
--   The Mom Disc construction uses the disc of roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormDiscriminantSuperlatticeOddIndexEq.lean#L22-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormDiscriminantSuperlatticeOddIndexEq.lean#L22-L37

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulPowTwoLeTripleProdOfGe
import Definitions.hex_a3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeierstrassPSuperlatticeHalfPeriodProdStatement
import Definitions.hex_c1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormDiscriminantSuperlatticeOddIndexEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.MomDisc

theorem GlobalTheory.MomDisc.disc_of_roots {g2 g3 a b c : ℂ} (ha : 4 * a ^ 3 - g2 * a - g3 = 0) (hb : 4 * b ^ 3 - g2 * b - g3 = 0)
    (hc : 4 * c ^ 3 - g2 * c - g3 = 0) (hab : a - b ≠ 0) (hac : a - c ≠ 0) (hbc : b - c ≠ 0) :
    g2 ^ 3 - 27 * g3 ^ 2 = 16 * ((a - b) * (a - c) * (b - c)) ^ 2 := by sorry
