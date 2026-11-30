-- Prove2me | Theorems.hex_10.hex_bf.Thm_GlobalTheory_SignedHC_example_discrete_parameter
-- name    : GlobalTheory.SignedHC.example_discrete_parameter
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:58:23.744008+00:00
-- url     : https://prove2.me/theorems/10bfdd43-6fbc-5fc6-9243-7c2e4389ef6a
-- title:
--   Signed HC: example discrete parameter
-- statement:
--   The Signed HC construction uses the example discrete parameter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L1031-L1031
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L1031-L1031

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

theorem GlobalTheory.SignedHC.example_discrete_parameter : exGrid.parD0 = {(2, true), (1, true), (0, true), (-1, true), (-7, false)} := by sorry
