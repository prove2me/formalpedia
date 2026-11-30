-- Prove2me | solution 1 for GroundTheory.PAdicHodge.kummerEta_eq_epsPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:00:02.294225+00:00
-- url     : https://prove2.me/submissions/16ccc69c-91f9-4080-88bd-f680b0656ee5

import Mathlib
import Definitions.hex_5c.hex_c6.Def_GroundTheory_PAdicHodge_BStPeriod
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_79.hex_3a.Def_GroundTheory_PAdicHodge_WAKummerEps
import Theorems.hex_0b.hex_d6.Thm_GroundTheory_PAdicHodge_tilt_mul_left_cancel
import Theorems.hex_95.hex_fb.Thm_GroundTheory_PAdicHodge_tiltGal_eq_mul_epsPow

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
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "φi" => RingEquiv.symm (_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p)
attribute [local instance] GroundTheory.PAdicHodge.instNeZeroPowPrime
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace GroundTheory.PAdicHodge
theorem _root_.solution {ε : 𝒪♭} (hε : PreTilt.untilt ε = 1) (hζ : PreTilt.untilt (φi ε) ≠ 1)
    (σ : Gal(PadicAlgCl p/K)) : kummerEta σ = epsPow hε (kummerC hε hζ σ) :=
  tilt_mul_left_cancel pFlat_ne_zero ((pFlat_mul_kummerEta σ).symm.trans
    (tiltGal_eq_mul_epsPow hε hζ pFlat_ne_zero gal_smul_coe_untilt_pFlat σ))
end GroundTheory.PAdicHodge
