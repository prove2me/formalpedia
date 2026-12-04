-- Prove2me | Theorems.hex_00.hex_b4.Thm_GlobalTheory_Hk3_IntWitt_residue_eq_zero_iff_dvdPow
-- name    : GlobalTheory.Hk3.IntWitt.residue_eq_zero_iff_dvdPow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:52:28.9354+00:00
-- url     : https://prove2.me/theorems/00b49e92-4688-588f-bc46-ca91328b3986
-- title:
--   Int Witt: residue eq zero iff dvd Pow
-- statement:
--   The Int Witt construction uses the residue eq zero iff dvd Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIntegralDualOfIndependentModUniformizer.lean#L43-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIntegralDualOfIndependentModUniformizer.lean#L43-L68

import Mathlib
import Definitions.hex_bb.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DvdPowZeroIff
import Definitions.hex_7e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralDualOfIndependentModUniformizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.IntWitt
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.Hk3.IntWitt.residue_eq_zero_iff_dvdPow {ϖ : L}
    (hϖ : Valued.v ϖ = ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)))
    (x : (Valued.v : Valuation L (WithZero (Multiplicative ℤ))).valuationSubring) :
    IsLocalRing.residue _ x = 0 ↔ DvdPow ϖ 1 (x : L) := by sorry
