-- Prove2me | Theorems.hex_24.hex_a5.Thm_GlobalTheory_AnArc_dualForm_im_of_real
-- name    : GlobalTheory.AnArc.dualForm_im_of_real
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T12:42:32.911209+00:00
-- url     : https://prove2.me/theorems/24a5ff8b-6079-4529-a998-2772a2c45760
-- title:
--   An Arc: dual Form im of real
-- statement:
--   The An Arc construction uses the dual Form im of real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TorusProjPeriodZeroEqReal.lean#L341-L344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TorusProjPeriodZeroEqReal.lean#L341-L344

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_7c.hex_17.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_DegeneratingToriPeriodMapEqBaseOfYEqZero
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusProjPeriodZeroEqReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (hermForm eTwoPi)
open Matrix
open GlobalTheory.AnArc
variable {O : Type} [CommRing O] [StarRing O] (A : AnArc O)

theorem GlobalTheory.AnArc.dualForm_im_of_real (w : ℂ) {r r' : A.X →+ ℂ} (hr : ∀ x, (r x).im = 0) (hr' : ∀ x, (r' x).im = 0) :
    (A.dualForm w r r').im = 0 := by sorry
