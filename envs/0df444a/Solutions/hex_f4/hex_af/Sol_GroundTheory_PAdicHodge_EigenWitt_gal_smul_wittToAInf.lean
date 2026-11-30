-- Prove2me | solution 1 for GroundTheory.PAdicHodge.EigenWitt.gal_smul_wittToAInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:33:18.201525+00:00
-- url     : https://prove2.me/submissions/d594ac60-cb1b-49c8-b6c3-999b976082b7

import Mathlib
import Definitions.hex_1a.hex_ed.Def_GroundTheory_PAdicHodge_AInfGalois
import Definitions.hex_0f.hex_44.Def_GroundTheory_PAdicHodge_TiltAlgClosed
import Definitions.hex_ff.hex_c9.Def_GroundTheory_PAdicHodge_TiltField
import Definitions.hex_87.hex_51.Def_GroundTheory_PAdicHodge_BdRAlg
import Definitions.hex_54.hex_fc.Def_GroundTheory_PAdicHodge_BCrisEigenWitt
import Theorems.hex_12.hex_5d.Thm_GroundTheory_PAdicHodge_EigenWitt_fpbarToPreTilt_galFpbar
import Theorems.hex_10.hex_42.Thm_GroundTheory_PAdicHodge_AInf_gal_smul_coeff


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
namespace GroundTheory.PAdicHodge.EigenWitt
theorem _root_.solution (σ : Gal(PadicAlgCl p/K)) (x : WittVector p (Fpbar p)) :
    σ • wittToAInf x = wittToAInf (WittVector.map (galFpbar σ) x) := by
  ext n
  rw [AInf.gal_smul_coeff, wittToAInf, WittVector.map_coeff, WittVector.map_coeff,
    WittVector.map_coeff, fpbarToPreTilt_galFpbar]
end GroundTheory.PAdicHodge.EigenWitt
