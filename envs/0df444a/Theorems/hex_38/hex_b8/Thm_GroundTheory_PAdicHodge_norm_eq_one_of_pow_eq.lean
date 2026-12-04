-- Prove2me | Theorems.hex_38.hex_b8.Thm_GroundTheory_PAdicHodge_norm_eq_one_of_pow_eq
-- name    : GroundTheory.PAdicHodge.norm_eq_one_of_pow_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:59:48.76341+00:00
-- url     : https://prove2.me/theorems/38b8ddf5-eb82-5baf-a099-03ebc67d97e2
-- title:
--   PAdic Hodge: norm eq one of pow eq
-- statement:
--   The PAdic Hodge construction uses the norm eq one of pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsNormLeOfNormLtOneFinite.lean#L383-L385
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsNormLeOfNormLtOneFinite.lean#L383-L385

import Mathlib
import Definitions.hex_2d.hex_07.Def_GroundTheory_PAdicHodge_WAKummerLog
import Definitions.hex_ed.hex_e4.Def_GroundTheory_PAdicHodge_BCrisRegularFinal
import Definitions.hex_0f.hex_84.Def_GroundTheory_PAdicHodge_BdRInvariants
import Definitions.hex_66.hex_0c.Def_GroundTheory_PAdicHodge_AxLemma
import Definitions.hex_1b.hex_e5.Def_GroundTheory_PAdicHodge_FundamentalSeqSurj
import Definitions.hex_5c.hex_44.Def_GroundTheory_PAdicHodge_ExistsNormLeOfNormLtOneFinite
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
open _root_.WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "φi" => RingEquiv.symm (_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p)
attribute [local instance] GroundTheory.PAdicHodge.instNeZeroPowPrime'
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
omit [Fact p.Prime]

theorem GroundTheory.PAdicHodge.norm_eq_one_of_pow_eq {E : Type*} [NormedField E] {z : E} {N : ℕ} (hN : N ≠ 0)
    (h : ‖z‖ ^ N = 1) : ‖z‖ = 1 := by sorry
