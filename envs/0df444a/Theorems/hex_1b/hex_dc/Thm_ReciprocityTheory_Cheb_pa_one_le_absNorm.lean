-- Prove2me | Theorems.hex_1b.hex_dc.Thm_ReciprocityTheory_Cheb_pa_one_le_absNorm
-- name    : ReciprocityTheory.Cheb.pa_one_le_absNorm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T10:48:36.43841+00:00
-- url     : https://prove2.me/theorems/1bdc3305-db86-45d8-81e7-5b1cca018061
-- title:
--   Cheb: pa one le abs Norm
-- statement:
--   The Cheb construction uses the pa one le abs Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/Chebotarev/PrimeAsymp.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/Chebotarev/PrimeAsymp.lean#L15-L20

import Definitions.hex_eb.hex_e8.Def_ReciprocityTheory_Chebotarev_CasimirPowerSurjectiveSymmetric
import Definitions.hex_b7.hex_d8.Def_ReciprocityTheory_Chebotarev_EulerSum
import Definitions.hex_fb.hex_b9.Def_ReciprocityTheory_Chebotarev_EulerLim
import Definitions.hex_bb.hex_87.Def_ReciprocityTheory_Chebotarev_PrimeAsymp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Filter Topology
open ReciprocityTheory ReciprocityTheory.Cheb

theorem ReciprocityTheory.Cheb.pa_one_le_absNorm {E : Type} [Field E] [NumberField E] (a : NZIdeal E) :
    (1 : ℝ) ≤ ((Ideal.absNorm a.1 : ℕ) : ℝ) := by sorry
