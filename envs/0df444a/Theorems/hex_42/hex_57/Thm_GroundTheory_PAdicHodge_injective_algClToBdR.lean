-- Prove2me | Theorems.hex_42.hex_57.Thm_GroundTheory_PAdicHodge_injective_algClToBdR
-- name    : GroundTheory.PAdicHodge.injective_algClToBdR
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:29:55.385951+00:00
-- url     : https://prove2.me/theorems/4257d09d-19b2-4dc9-9322-f6d18138e293
-- title:
--   PAdic Hodge: injective alg Cl To Bd R
-- statement:
--   The PAdic Hodge construction uses the injective alg Cl To Bd R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRAlgCl.lean#L128-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRAlgCl.lean#L128-L129

import Mathlib
import Definitions.hex_87.hex_51.Def_GroundTheory_PAdicHodge_BdRAlg
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_25.hex_28.Def_GroundTheory_PAdicHodge_BdRAlgCl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable (p : ℕ) [Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔪" => maximalIdeal (BDeRhamPlus (normInteger ℂ_[p]) p)

theorem GroundTheory.PAdicHodge.injective_algClToBdR : Function.Injective (algClToBdR p) := by sorry
