-- Prove2me | Theorems.hex_26.hex_57.Thm_GroundTheory_PAdicHodge_mk_succ_algClToBdR
-- name    : GroundTheory.PAdicHodge.mk_succ_algClToBdR
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:49:44.33425+00:00
-- url     : https://prove2.me/theorems/265789fe-5282-5854-879b-c7a2bb67ae67
-- title:
--   PAdic Hodge: mk succ alg Cl To Bd R
-- statement:
--   The PAdic Hodge construction uses the mk succ alg Cl To Bd R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRAlgCl.lean#L111-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRAlgCl.lean#L111-L113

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

theorem GroundTheory.PAdicHodge.mk_succ_algClToBdR (n : ℕ) (x : PadicAlgCl p) :
    Ideal.Quotient.mk (𝔪 ^ (n + 1)) (algClToBdR p x) = algClToQuot p n x := by sorry
