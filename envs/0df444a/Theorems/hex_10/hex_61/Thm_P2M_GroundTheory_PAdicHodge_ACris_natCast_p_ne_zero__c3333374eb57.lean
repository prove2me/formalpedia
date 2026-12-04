-- Prove2me | Theorems.hex_10.hex_61.Thm_P2M_GroundTheory_PAdicHodge_ACris_natCast_p_ne_zero__c3333374eb57
-- name    : P2M_GroundTheory_PAdicHodge_ACris_natCast_p_ne_zero__c3333374eb57
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:07:16.300236+00:00
-- url     : https://prove2.me/theorems/10613e8e-0b5e-5b2a-9e29-6c53aacd2b16
-- title:
--   P2 M Ground Theory PAdic Hodge ACris nat Cast p ne zero  c3333374eb57: P2 M Ground Theory PAdic Hodge ACris nat Cast p ne zero  c3333374eb57
-- statement:
--   The P2 M Ground Theory PAdic Hodge ACris nat Cast p ne zero  c3333374eb57 construction uses the P2 M Ground Theory PAdic Hodge ACris nat Cast p ne zero  c3333374eb57 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqFixed.lean#L90-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqFixed.lean#L90-L93

import Mathlib
import Definitions.hex_1b.hex_e5.Def_GroundTheory_PAdicHodge_FundamentalSeqSurj
import Definitions.hex_49.hex_3c.Def_GroundTheory_PAdicHodge_FundamentalSeqFixed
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
open _root_.WittVector Polynomial
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔭" => Ideal.span {(p : ACris ℂ_[p] p)}
local notation "θdR" => IsPerfectoidField.thetaBDeRhamPlusField (K := ℂ_[p]) p

theorem P2M_GroundTheory_PAdicHodge_ACris_natCast_p_ne_zero__c3333374eb57 : (p : 𝒪) ≠ 0 := by sorry

alias «GroundTheory».«PAdicHodge».«ACris».«natCast_p_ne_zero'» := P2M_GroundTheory_PAdicHodge_ACris_natCast_p_ne_zero__c3333374eb57
