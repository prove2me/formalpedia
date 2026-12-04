-- Prove2me | Theorems.hex_42.hex_c3.Thm_GlobalTheory_CompHt_Test_imageDeg_line_zero
-- name    : GlobalTheory.CompHt.Test.imageDeg_line_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:18:14.692729+00:00
-- url     : https://prove2.me/theorems/42c3a793-5a62-5aea-ab23-099cc7fd192d
-- title:
--   Test: image Deg line zero
-- statement:
--   The Test construction uses the image Deg line zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotIsChowFormIntLineZero.lean#L46-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotIsChowFormIntLineZero.lean#L46-L51

import Mathlib
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_11.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsChowFormIntLineZero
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
open GlobalTheory GlobalTheory.CompHt GlobalTheory.CompHt.Test
open MvPolynomial NumberField IsDedekindDomain Module Filter GlobalTheory.ChowHt GlobalTheory.AllWt GlobalTheory.CompHt
open scoped ENNReal

theorem GlobalTheory.CompHt.Test.imageDeg_line_zero : imageDeg (stdPoint 2) 0 = 0 := by sorry
