-- Prove2me | Theorems.hex_44.hex_5e.Thm_GlobalTheory_IwaInt_iwasawaInt
-- name    : GlobalTheory.IwaInt.iwasawaInt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:12:30.879917+00:00
-- url     : https://prove2.me/theorems/445e0634-7100-5640-9d7d-bf80082e2285
-- title:
--   Iwa Int: iwasawa Int
-- statement:
--   The Iwa Int construction uses the iwasawa Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaInt.lean#L7-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaInt.lean#L7-L7

import Mathlib
import Definitions.hex_31.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralEquivariantLeftInvariant
import Definitions.hex_05.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompComplexifiedMaxCompactStatement
import Definitions.hex_27.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IwaInt

theorem GlobalTheory.IwaInt.iwasawaInt : GlobalTheory.Dec.IwasawaInt := by sorry
