-- Prove2me | Theorems.hex_02.hex_ac.Thm_GroundTheory_PAdicHodge_EigenWitt_exists_map_eq_mul
-- name    : GroundTheory.PAdicHodge.EigenWitt.exists_map_eq_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:50:08.107162+00:00
-- url     : https://prove2.me/theorems/02ac7cda-64bf-550d-8e52-e4347715e40f
-- title:
--   Eigen Witt: exists map eq mul
-- statement:
--   The Eigen Witt construction uses the exists map eq mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenWitt.lean#L225-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenWitt.lean#L225-L261

import Mathlib
import Definitions.hex_1a.hex_ed.Def_GroundTheory_PAdicHodge_AInfGalois
import Definitions.hex_0f.hex_44.Def_GroundTheory_PAdicHodge_TiltAlgClosed
import Definitions.hex_ff.hex_c9.Def_GroundTheory_PAdicHodge_TiltField
import Definitions.hex_87.hex_51.Def_GroundTheory_PAdicHodge_BdRAlg
import Definitions.hex_54.hex_fc.Def_GroundTheory_PAdicHodge_BCrisEigenWitt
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
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "C♭" => Tilt ℂ_[p] NormedField.valuation (normInteger ℂ_[p]) normInteger_integers p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}

theorem GroundTheory.PAdicHodge.EigenWitt.exists_map_eq_mul {w : ℤ_[p]ˣ} {b : (WittVector p (Fpbar p))ˣ}
    (hb : WittVector.frobenius (b : WittVector p (Fpbar p)) = (b : WittVector p (Fpbar p)) * padicIntToWittFpbar (w : ℤ_[p]))
    (τ : Fpbar p →+* Fpbar p) :
    ∃ z : ℤ_[p], WittVector.map τ (b : WittVector p (Fpbar p)) = padicIntToWittFpbar z * b := by sorry
