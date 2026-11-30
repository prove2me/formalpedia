-- Prove2me | Theorems.hex_37.hex_f7.Thm_ReciprocityTheory_Cheb_summable_idealZetaR
-- name    : ReciprocityTheory.Cheb.summable_idealZetaR
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T10:48:54.389329+00:00
-- url     : https://prove2.me/theorems/37f7cd8e-b315-4473-9d68-73a2c0136f15
-- title:
--   Cheb: summable ideal Zeta R
-- statement:
--   The Cheb construction uses the summable ideal Zeta R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/Chebotarev/EulerSum.lean#L36-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/Chebotarev/EulerSum.lean#L36-L53

import Definitions.hex_ad.hex_26.Def_ReciprocityTheory_Chebotarev_NZIdeal
import Definitions.hex_b7.hex_d8.Def_ReciprocityTheory_Chebotarev_EulerSum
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

theorem ReciprocityTheory.Cheb.summable_idealZetaR (E : Type) [Field E] [NumberField E] {s : ℝ} (hs : 1 < s) :
    Summable fun n : ℕ =>
      (Nat.card {I : Ideal (𝓞 E) // Ideal.absNorm I = n} : ℝ) * (n : ℝ) ^ (-s) := by sorry
