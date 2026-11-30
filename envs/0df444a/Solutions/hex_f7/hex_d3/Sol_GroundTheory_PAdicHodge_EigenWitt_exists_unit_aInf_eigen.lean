-- Prove2me | solution 1 for GroundTheory.PAdicHodge.EigenWitt.exists_unit_aInf_eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:29:06.325903+00:00
-- url     : https://prove2.me/submissions/8b6b5b5c-2550-49d8-9445-c1c231deb24e

import Mathlib
import Definitions.hex_1a.hex_ed.Def_GroundTheory_PAdicHodge_AInfGalois
import Definitions.hex_0f.hex_44.Def_GroundTheory_PAdicHodge_TiltAlgClosed
import Definitions.hex_ff.hex_c9.Def_GroundTheory_PAdicHodge_TiltField
import Definitions.hex_87.hex_51.Def_GroundTheory_PAdicHodge_BdRAlg
import Definitions.hex_54.hex_fc.Def_GroundTheory_PAdicHodge_BCrisEigenWitt
import Theorems.hex_f4.hex_af.Thm_GroundTheory_PAdicHodge_EigenWitt_gal_smul_wittToAInf
import Theorems.hex_ad.hex_39.Thm_GroundTheory_PAdicHodge_EigenWitt_wittToAInf_padicIntToWittFpbar
import Theorems.hex_75.hex_17.Thm_GroundTheory_PAdicHodge_EigenWitt_exists_frobenius_eq_mul
import Theorems.hex_02.hex_ac.Thm_GroundTheory_PAdicHodge_EigenWitt_exists_map_eq_mul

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
theorem _root_.solution (w : ℤ_[p]ˣ) :
    ∃ b : (WittVector p (Fpbar p))ˣ,
      WittVector.frobenius (b : WittVector p (Fpbar p)) = (b : WittVector p (Fpbar p)) * padicIntToWittFpbar (w : ℤ_[p]) ∧
      ∀ σ : Gal(PadicAlgCl p/K), ∃ z : ℤ_[p],
        σ • wittToAInf (b : WittVector p (Fpbar p)) =
          IsPerfectoidField.padicIntToWitt p z * wittToAInf (b : WittVector p (Fpbar p)) := by
  obtain ⟨b, hb⟩ := exists_frobenius_eq_mul w
  refine ⟨b, hb, fun σ => ?_⟩
  obtain ⟨z, hz⟩ := exists_map_eq_mul hb (galFpbar σ)
  refine ⟨z, ?_⟩
  rw [gal_smul_wittToAInf, hz, map_mul, wittToAInf_padicIntToWittFpbar]
end GroundTheory.PAdicHodge.EigenWitt
