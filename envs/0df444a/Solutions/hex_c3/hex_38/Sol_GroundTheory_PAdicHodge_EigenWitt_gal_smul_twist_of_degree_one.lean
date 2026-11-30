-- Prove2me | solution 1 for GroundTheory.PAdicHodge.EigenWitt.gal_smul_twist_of_degree_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:32:04.718319+00:00
-- url     : https://prove2.me/submissions/58b03cd0-9c1b-498d-979b-6dbdff2ca1df

import Mathlib
import Definitions.hex_54.hex_fc.Def_GroundTheory_PAdicHodge_BCrisEigenWitt
import Definitions.hex_33.hex_82.Def_GroundTheory_PAdicHodge_LocalBridge
import Definitions.hex_28.hex_50.Def_GroundTheory_PAdicHodge_UnramifiedACris
import Definitions.hex_0a.hex_04.Def_GroundTheory_PAdicHodge_UnramifiedClosure
import Definitions.hex_b9.hex_42.Def_GroundTheory_LocalFields_WeilGroupDefs
import Definitions.hex_5e.hex_9b.Def_GroundTheory_PAdicHodge_BCrisEigenFrob
import Theorems.hex_66.hex_e2.Thm_GroundTheory_PAdicHodge_EigenWitt_galFpbar_eq_pow_of_degree_one
import Theorems.hex_79.hex_73.Thm_GroundTheory_PAdicHodge_EigenWitt_map_iterateFrobenius
import Theorems.hex_1b.hex_5a.Thm_GroundTheory_PAdicHodge_EigenWitt_iterate_frobenius_eq_mul
import Theorems.hex_49.hex_a4.Thm_GroundTheory_LocalField_WeilGroup_ext
import Theorems.hex_f4.hex_af.Thm_GroundTheory_PAdicHodge_EigenWitt_gal_smul_wittToAInf
import Theorems.hex_ad.hex_39.Thm_GroundTheory_PAdicHodge_EigenWitt_wittToAInf_padicIntToWittFpbar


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
namespace GroundTheory.PAdicHodge.EigenWitt
theorem _root_.solution {w : ℤ_[p]ˣ} {b : WittVector p (Fpbar p)}
    (hb : WittVector.frobenius b = b * padicIntToWittFpbar (w : ℤ_[p])) {f : ℕ}
    (hq : Nat.card 𝓀[L] = p ^ f) {σ : Gal(PadicAlgCl p/L)}
    (hσ : unramifiedDegree L (PadicAlgCl p) σ = Multiplicative.ofAdd 1) :
    σ • wittToAInf b = IsPerfectoidField.padicIntToWitt p ((w : ℤ_[p]) ^ f) * wittToAInf b := by
  have e : galFpbar σ = iterateFrobenius (Fpbar p) p f := by
    ext a
    rw [galFpbar_eq_pow_of_degree_one hσ, hq, iterateFrobenius_def]
  rw [gal_smul_wittToAInf, e, map_iterateFrobenius, iterate_frobenius_eq_mul hb, map_mul,
    wittToAInf_padicIntToWittFpbar, mul_comm]
end GroundTheory.PAdicHodge.EigenWitt
