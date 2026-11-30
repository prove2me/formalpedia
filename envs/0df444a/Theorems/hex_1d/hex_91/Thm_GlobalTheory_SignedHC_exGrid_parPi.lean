-- Prove2me | Theorems.hex_1d.hex_91.Thm_GlobalTheory_SignedHC_exGrid_parPi
-- name    : GlobalTheory.SignedHC.exGrid_parPi
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:58:22.400985+00:00
-- url     : https://prove2.me/theorems/1d917241-b117-5f65-8f76-f13bcf11995b
-- title:
--   Signed HC: ex Grid par Pi
-- statement:
--   The Signed HC construction uses the ex Grid par Pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L1036-L1037
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L1036-L1037

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
open GlobalTheory GlobalTheory.SignedHC

theorem GlobalTheory.SignedHC.exGrid_parPi : exGrid.parPi 1 = {(53 / 2, false), (37 / 2, true), (29 / 2, true), (27 / 2, true), (21 / 2, true),
    (3 / 2, true), (1 / 2, true), (-1 / 2, true)} := by sorry
