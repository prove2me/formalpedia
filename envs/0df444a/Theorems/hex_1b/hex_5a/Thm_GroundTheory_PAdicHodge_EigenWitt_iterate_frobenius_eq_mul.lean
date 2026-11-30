-- Prove2me | Theorems.hex_1b.hex_5a.Thm_GroundTheory_PAdicHodge_EigenWitt_iterate_frobenius_eq_mul
-- name    : GroundTheory.PAdicHodge.EigenWitt.iterate_frobenius_eq_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:49:10.836767+00:00
-- url     : https://prove2.me/theorems/1b5a0081-dc33-5fbb-9fbe-36c95bb703b9
-- title:
--   Eigen Witt: iterate frobenius eq mul
-- statement:
--   The Eigen Witt construction uses the iterate frobenius eq mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenFrob.lean#L156-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenFrob.lean#L156-L164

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

theorem GroundTheory.PAdicHodge.EigenWitt.iterate_frobenius_eq_mul {w : ℤ_[p]ˣ} {b : WittVector p (Fpbar p)}
    (hb : WittVector.frobenius b = b * padicIntToWittFpbar (w : ℤ_[p])) (f : ℕ) :
    WittVector.frobenius^[f] b = b * padicIntToWittFpbar ((w : ℤ_[p]) ^ f) := by sorry
