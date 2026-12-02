-- Prove2me | Theorems.hex_00.hex_4a.Thm_GroundTheory_PAdicHodge_ACris_phi_logTermJA
-- name    : GroundTheory.PAdicHodge.ACris.phi_logTermJA
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:21:40.956571+00:00
-- url     : https://prove2.me/theorems/004a87b0-3796-51a6-a172-bda2089ed0ee
-- title:
--   ACris: phi log Term JA
-- statement:
--   The ACris construction uses the phi log Term JA property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqLog.lean#L187-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqLog.lean#L187-L189

import Mathlib
import Definitions.hex_0b.hex_63.Def_GroundTheory_PAdicHodge_ACrisPhi
import Definitions.hex_4a.hex_6d.Def_GroundTheory_PAdicHodge_FundamentalSeqLog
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
open _root_.WittVector
open GroundTheory.PAdicHodge.ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "φ" => WittVector.frobeniusEquiv p (PreTilt (normInteger K) p)
local notation "𝔭" => Ideal.span {(p : ACris K p)}
local notation "𝔭₀" => Ideal.span {(p : ACrisZero K p)}

theorem GroundTheory.PAdicHodge.ACris.phi_logTermJA {x : AInf K p} (hx : x ∈ pdIdeal K p) (hφ : φ x ∈ pdIdeal K p) (n : ℕ) :
    phi K p (logTermJA hx n) = logTermJA hφ n := by sorry
