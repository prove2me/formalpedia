-- Prove2me | Theorems.hex_19.hex_66.Thm_GroundTheory_PAdicHodge_thetaAlgHom_apply
-- name    : GroundTheory.PAdicHodge.thetaAlgHom_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T07:24:26.95193+00:00
-- url     : https://prove2.me/theorems/1966d607-8766-4c46-bb6c-f29c5cc8a070
-- title:
--   PAdic Hodge: theta Alg Hom apply
-- statement:
--   The PAdic Hodge construction uses the theta Alg Hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRAlg.lean#L108-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRAlg.lean#L108-L109

import Mathlib
import Definitions.hex_9a.hex_c1.Def_GroundTheory_PAdicHodge_ThetaPlus
import Definitions.hex_87.hex_51.Def_GroundTheory_PAdicHodge_BdRAlg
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
open GroundTheory GroundTheory.PAdicHodge
open Ideal WittVector IsLocalRing
variable (p : ℕ) [Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p

theorem GroundTheory.PAdicHodge.thetaAlgHom_apply (x : 𝔹) :
    thetaAlgHom p x = IsPerfectoidField.thetaBDeRhamPlusField p x := by sorry
