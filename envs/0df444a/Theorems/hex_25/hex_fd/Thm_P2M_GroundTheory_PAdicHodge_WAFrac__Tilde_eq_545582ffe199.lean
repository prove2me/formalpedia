-- Prove2me | Theorems.hex_25.hex_fd.Thm_P2M_GroundTheory_PAdicHodge_WAFrac__Tilde_eq_545582ffe199
-- name    : P2M_GroundTheory_PAdicHodge_WAFrac__Tilde_eq_545582ffe199
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T00:03:50.243179+00:00
-- url     : https://prove2.me/theorems/25fd80b3-cb42-54ce-a6c3-961794545e56
-- title:
--   P2 M Ground Theory PAdic Hodge WAFrac  Tilde eq 545582ffe199: P2 M Ground Theory PAdic Hodge WAFrac  Tilde eq 545582ffe199
-- statement:
--   The P2 M Ground Theory PAdic Hodge WAFrac  Tilde eq 545582ffe199 construction uses the P2 M Ground Theory PAdic Hodge WAFrac  Tilde eq 545582ffe199 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracOrbit.lean#L409-L417
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracOrbit.lean#L409-L417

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

theorem P2M_GroundTheory_PAdicHodge_WAFrac__Tilde_eq_545582ffe199 : (𝓣).πTilde = (p : (𝓣).RobbaTilde) := by sorry

alias «GroundTheory».«PAdicHodge».«WAFrac».«πTilde_eq» := P2M_GroundTheory_PAdicHodge_WAFrac__Tilde_eq_545582ffe199
