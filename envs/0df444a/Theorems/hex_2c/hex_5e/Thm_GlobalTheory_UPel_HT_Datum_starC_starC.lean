-- Prove2me | Theorems.hex_2c.hex_5e.Thm_GlobalTheory_UPel_HT_Datum_starC_starC
-- name    : GlobalTheory.UPel.HT.Datum.starC_starC
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T22:40:25.744806+00:00
-- url     : https://prove2.me/theorems/2c5e4bdc-3d20-4ee0-b02a-9ea049d756cd
-- title:
--   Datum: star C star C
-- statement:
--   The Datum construction uses the star C star C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MemUQptsStarCIff.lean#L135-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MemUQptsStarCIff.lean#L135-L135

import Mathlib
import Definitions.hex_84.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIntMulIntegral
import Definitions.hex_31.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemUQptsStarCIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime] (D : Datum p)

theorem GlobalTheory.UPel.HT.Datum.starC_starC (g : D.endO) : (D.starC (D.starC g).unop).unop = g := by sorry
