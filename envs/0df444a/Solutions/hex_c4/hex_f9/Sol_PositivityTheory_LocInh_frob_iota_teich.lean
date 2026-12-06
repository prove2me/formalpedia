-- Prove2me | solution 1 for PositivityTheory.LocInh.frob_iota_teich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:52:33.579516+00:00
-- url     : https://prove2.me/submissions/c631abfd-2835-4de5-aa33-620ec4f4d18f

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
import Theorems.hex_8c.hex_e8.Thm_GroundTheory_PAdicHodge_ACris_eq_of_pow_eq_one_of_theta_eq
import Theorems.hex_5b.hex_da.Thm_GroundTheory_PAdicHodge_ACris_norm_eq_one_of_pow_eq_one
import Theorems.hex_1b.hex_58.Thm_GroundTheory_PAdicHodge_ACris_thetaField_iota
import Theorems.hex_47.hex_f4.Thm_GroundTheory_PAdicHodge_ACris_theta_algebraMap
import Theorems.hex_0f.hex_36.Thm_GroundTheory_PAdicHodge_norm_eq_one_of_pow_eq_one
import Theorems.hex_fd.hex_ca.Thm_GroundTheory_PAdicHodge_thetaAlgHom_algClToBdR
import Theorems.hex_19.hex_66.Thm_GroundTheory_PAdicHodge_thetaAlgHom_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]
namespace PositivityTheory.LocInh
theorem _root_.solution {ζ : PadicAlgCl l} {m : ℕ} (hm : 0 < m) (hζ : ζ ^ m = 1)
    (x : PreTilt ↥(normInteger ℂ_[l]) l) (hx : x ^ m = 1)
    (hu : ((PreTilt.untilt x : ↥(normInteger ℂ_[l])) : ℂ_[l]) = (ζ : ℂ_[l])) :
    ACris.iota ℂ_[l] l (algebraMap (AInf ℂ_[l] l) (ACris.ACris ℂ_[l] l)
      (WittVector.teichmuller l x)) = algClToBdR l ζ := by
  have hζ0 : (ζ : ℂ_[l]) ≠ 0 := by
    intro h
    have := ACris.norm_eq_one_of_pow_eq_one hm (show (ζ : ℂ_[l]) ^ m = 1 by
      rw [PadicComplex.coe_eq, ← map_pow, hζ, map_one])
    rw [h, norm_zero] at this
    exact zero_ne_one this
  apply ACris.eq_of_pow_eq_one_of_theta_eq hm
  · rw [← map_pow, ← map_pow, ← map_pow, hx, map_one, map_one, map_one]
  · rw [← map_pow, hζ, map_one]
  · rw [thetaAlgHom_apply, ACris.thetaField_iota, ACris.theta_algebraMap,
      WittVector.fontaineTheta_teichmuller, hu, thetaAlgHom_algClToBdR]
  · rw [thetaAlgHom_algClToBdR]; exact hζ0
end PositivityTheory.LocInh
