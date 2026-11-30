-- Prove2me | Theorems.hex_2b.hex_49.Thm_GroundTheory_PAdicHodge_eq_algClToBdR
-- name    : GroundTheory.PAdicHodge.eq_algClToBdR
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:54:03.740592+00:00
-- url     : https://prove2.me/theorems/2b49dc0a-7168-5248-89ed-0fd101f48cdc
-- title:
--   PAdic Hodge: eq alg Cl To Bd R
-- statement:
--   The PAdic Hodge construction uses the eq alg Cl To Bd R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRAlgCl.lean#L118-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRAlgCl.lean#L118-L126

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

theorem GroundTheory.PAdicHodge.eq_algClToBdR (g : PadicAlgCl p →ₐ[ℚ_[p]] 𝔹) (hg : ∀ x, thetaAlgHom p (g x) = (x : ℂ_[p])) :
    g = algClToBdR p := by sorry
