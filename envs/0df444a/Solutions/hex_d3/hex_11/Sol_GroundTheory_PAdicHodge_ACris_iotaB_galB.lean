-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.iotaB_galB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:50:48.116204+00:00
-- url     : https://prove2.me/submissions/9f4ca1f1-7c99-417e-86eb-a070197c297c

import Mathlib
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_a8.hex_16.Def_GroundTheory_PAdicHodge_BCrisRegular
import Theorems.hex_a2.hex_cf.Thm_P2M_GroundTheory_PAdicHodge_awayLift_algebraMap__ad89b4de63f2
import Theorems.hex_65.hex_1f.Thm_GroundTheory_PAdicHodge_awayLift_comp_eq
import Theorems.hex_3a.hex_a9.Thm_GroundTheory_PAdicHodge_ACris_galB_algebraMap
import Theorems.hex_df.hex_63.Thm_GroundTheory_PAdicHodge_ACris_iotaPlus_gal_smul
import Theorems.hex_e5.hex_af.Thm_GroundTheory_PAdicHodge_gal_smul_algebraMap_bDeRham
import Theorems.hex_07.hex_cb.Thm_GroundTheory_PAdicHodge_gal_smul_bDeRham_def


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
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
set_option maxHeartbeats 1600000
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (σ : Gal(PadicAlgCl p/K)) (x : BCris hε) :
    iotaB hε hζ (galB hε σ x) = σ • iotaB hε hζ x :=
  awayLift_comp_eq _ (isUnit_iotaPlus_periodT hε hζ) (galB hε σ) ((galBdRField σ : 𝔹dR ≃+* 𝔹dR) : 𝔹dR →+* 𝔹dR)
    (fun y => by
      rw [galB_algebraMap, awayLift_algebraMap', RingHom.comp_apply, RingHom.comp_apply,
        iotaPlus_gal_smul, RingHom.coe_coe, ← gal_smul_bDeRham_def, gal_smul_algebraMap_bDeRham]) x
end GroundTheory.PAdicHodge.ACris
