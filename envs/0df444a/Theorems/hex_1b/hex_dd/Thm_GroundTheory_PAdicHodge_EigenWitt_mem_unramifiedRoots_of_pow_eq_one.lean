-- Prove2me | Theorems.hex_1b.hex_dd.Thm_GroundTheory_PAdicHodge_EigenWitt_mem_unramifiedRoots_of_pow_eq_one
-- name    : GroundTheory.PAdicHodge.EigenWitt.mem_unramifiedRoots_of_pow_eq_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:46:39.826486+00:00
-- url     : https://prove2.me/theorems/1bdd3729-407b-5c36-ba02-18f431537ac1
-- title:
--   Eigen Witt: mem unramified Roots of pow eq one
-- statement:
--   The Eigen Witt construction uses the mem unramified Roots of pow eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenFrob.lean#L120-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenFrob.lean#L120-L122

import Mathlib
import Definitions.hex_54.hex_fc.Def_GroundTheory_PAdicHodge_BCrisEigenWitt
import Definitions.hex_33.hex_82.Def_GroundTheory_PAdicHodge_LocalBridge
import Definitions.hex_28.hex_50.Def_GroundTheory_PAdicHodge_UnramifiedACris
import Definitions.hex_0a.hex_04.Def_GroundTheory_PAdicHodge_UnramifiedClosure
import Definitions.hex_b9.hex_42.Def_GroundTheory_LocalFields_WeilGroupDefs
import Definitions.hex_5e.hex_9b.Def_GroundTheory_PAdicHodge_BCrisEigenFrob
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
open GroundTheory.PAdicHodge.EigenWitt
open Polynomial GroundTheory.LocalField
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
open ValuativeRel
variable {L : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] L]

theorem GroundTheory.PAdicHodge.EigenWitt.mem_unramifiedRoots_of_pow_eq_one {ζ : PadicAlgCl p} {n : ℕ} (hn : 0 < n)
    (hζ : ζ ^ (p ^ n - 1) = 1) : ζ ∈ unramifiedRoots L (PadicAlgCl p) := by sorry
