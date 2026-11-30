-- Prove2me | Theorems.hex_08.hex_3a.Thm_GroundTheory_PAdicHodge_gal_smul_fontaineT_eq
-- name    : GroundTheory.PAdicHodge.gal_smul_fontaineT_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:52:43.68485+00:00
-- url     : https://prove2.me/theorems/083a1879-26ef-545e-b1dc-7cc4a57db5da
-- title:
--   PAdic Hodge: gal smul fontaine T eq
-- statement:
--   The PAdic Hodge construction uses the gal smul fontaine T eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRTGalois.lean#L123-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRTGalois.lean#L123-L131

import Mathlib
import Definitions.hex_03.hex_eb.Def_GroundTheory_PAdicHodge_UntiltFrobeniusEquivSymmEpsilonNeOne
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Theorems.hex_46.hex_cd.Thm_GroundTheory_PAdicHodge_gal_smul_mem_maximalIdeal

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
open Ideal WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝕎𝒪♭" => WittVector p (PreTilt (normInteger ℂ_[p]) p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔪" => maximalIdeal (BDeRhamPlus (normInteger ℂ_[p]) p)
local notation "φi" => RingEquiv.symm (_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p)

theorem GroundTheory.PAdicHodge.gal_smul_fontaineT_eq {L : IntermediateField ℚ_[p] (PadicAlgCl p)}
    (σ : Gal(PadicAlgCl p/L)) {ε : 𝒪♭} (hε : PreTilt.untilt ε = 1) :
    σ • fontaineT ε hε = logOnePlus 𝔪 (σ • muBdR p ε) (gal_smul_mem_maximalIdeal σ (muBdR_mem hε)) := by sorry
