-- Prove2me | Theorems.hex_06.hex_df.Thm_GroundTheory_PAdicHodge_WAPeriodT_extNorm_awayToExt_invSelf
-- name    : GroundTheory.PAdicHodge.WAPeriodT.extNorm_awayToExt_invSelf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T00:02:49.536677+00:00
-- url     : https://prove2.me/theorems/06dfeca1-2558-57e1-847a-60d5ecd897c8
-- title:
--   WAPeriod T: ext Norm away To Ext inv Self
-- statement:
--   The WAPeriod T construction uses the ext Norm away To Ext inv Self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAPeriodT.lean#L44-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAPeriodT.lean#L44-L51

import Mathlib
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Definitions.hex_70.hex_37.Def_GroundTheory_PAdicHodge_WACommonKappa
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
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
open GroundTheory.PAdicHodge.WAPeriodT
open _root_.WittVector WittTilt PhiGamma TeichLift UniformSpace Laurent WAEval Filter Topology
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔪" => IsLocalRing.maximalIdeal (BDeRhamPlus (normInteger ℂ_[p]) p)

theorem GroundTheory.PAdicHodge.WAPeriodT.extNorm_awayToExt_invSelf (ρ : Set.Ioo (0 : ℝ) 1) (σ : Set.Ioc (0 : ℝ) ρ) :
    (𝓣).extNorm ρ σ (awayToExt p ρ (IsLocalization.Away.invSelf (p : AInf ℂ_[p] p))) = (σ : ℝ)⁻¹ := by sorry
