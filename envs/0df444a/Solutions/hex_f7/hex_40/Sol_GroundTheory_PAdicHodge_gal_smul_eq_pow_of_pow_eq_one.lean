-- Prove2me | solution 1 for GroundTheory.PAdicHodge.gal_smul_eq_pow_of_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:54:46.009962+00:00
-- url     : https://prove2.me/submissions/dff5d4f7-24e3-4c2b-96c1-c345f867a047

import Mathlib
import Definitions.hex_03.hex_eb.Def_GroundTheory_PAdicHodge_UntiltFrobeniusEquivSymmEpsilonNeOne
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Theorems.hex_31.hex_22.Thm_GroundTheory_PAdicHodge_exists_coe_eq_of_pow_eq_one
import Theorems.hex_0c.hex_16.Thm_GroundTheory_PAdicHodge_cycloChar_spec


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
open Ideal WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝕎𝒪♭" => WittVector p (PreTilt (normInteger ℂ_[p]) p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔪" => maximalIdeal (BDeRhamPlus (normInteger ℂ_[p]) p)
local notation "φi" => RingEquiv.symm (_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p)
namespace GroundTheory.PAdicHodge
theorem _root_.solution {L : IntermediateField ℚ_[p] (PadicAlgCl p)}
    (σ : Gal(PadicAlgCl p/L)) {x : ℂ_[p]} {N : ℕ} (hx : x ^ p ^ N = 1) :
    σ • x = x ^ (PadicInt.toZModPow N (cycloChar L σ : ℤ_[p])).val := by
  obtain ⟨y, rfl⟩ := exists_coe_eq_of_pow_eq_one (pow_ne_zero N (Fact.out : p.Prime).ne_zero) hx
  have hy : y ^ p ^ N = 1 := (algebraMap (PadicAlgCl p) ℂ_[p]).injective (by
    rw [map_pow, map_one]; exact hx)
  rw [gal_smul_coe, cycloChar_spec L σ hy]
  exact map_pow (algebraMap (PadicAlgCl p) ℂ_[p]) y _
end GroundTheory.PAdicHodge
