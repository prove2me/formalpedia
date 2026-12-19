-- Prove2me | Theorems.hex_40.hex_22.Thm_GroundTheory_PAdicHodge_WAFrac_normPtExt_eq_mul_of_assoc
-- name    : GroundTheory.PAdicHodge.WAFrac.normPtExt_eq_mul_of_assoc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T00:04:47.568048+00:00
-- url     : https://prove2.me/theorems/402286bc-8429-510e-af7e-fa2366bd83c9
-- title:
--   WAFrac: norm Pt Ext eq mul of assoc
-- statement:
--   The WAFrac construction uses the norm Pt Ext eq mul of assoc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracOrbit.lean#L279-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracOrbit.lean#L279-L304

import Mathlib
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_42.hex_b9.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialV
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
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
open GroundTheory.PAdicHodge.WAFrac
open _root_.WittVector WittTilt PhiGamma TeichLift UniformSpace WAEval WAPeriodT WABridge Filter
  Topology
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p

theorem GroundTheory.PAdicHodge.WAFrac.normPtExt_eq_mul_of_assoc {P Q : (𝓣).Pt} {u : (𝓣).int} (hu : IsUnit u)
    (h : (Q.1 : WC p) = u * P.1) (ρ0 : Set.Ioo (0 : ℝ) 1) :
    ∃ w w' : (𝓣).RobbaExt ρ0, (𝓣).normPtExt P.2 ρ0 = (𝓣).normPtExt Q.2 ρ0 * w ∧ w * w' = 1 := by sorry
