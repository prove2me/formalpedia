-- Prove2me | solution 1 for GroundTheory.PAdicHodge.gal_smul_algebraMap_bdR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:00:43.584143+00:00
-- url     : https://prove2.me/submissions/a2f194b5-1a80-4813-934d-ba8a6bf44dd3

import Mathlib
import Definitions.hex_87.hex_51.Def_GroundTheory_PAdicHodge_BdRAlg
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_25.hex_28.Def_GroundTheory_PAdicHodge_BdRAlgCl
import Theorems.hex_e1.hex_fb.Thm_GroundTheory_PAdicHodge_gal_smul_padicIntToWitt
import Theorems.hex_c1.hex_b2.Thm_GroundTheory_PAdicHodge_galBdR_apply
import Theorems.hex_e4.hex_96.Thm_GroundTheory_PAdicHodge_gal_smul_wittToBDeRhamPlus
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
namespace GroundTheory.PAdicHodge
theorem _root_.solution (σ : Gal(PadicAlgCl p/K)) (q : ℚ_[p]) :
    σ • algebraMap ℚ_[p] 𝔹 q = algebraMap ℚ_[p] 𝔹 q := by
  have h : (galBdR σ : 𝔹 →+* 𝔹).comp (algebraMap ℚ_[p] 𝔹) = algebraMap ℚ_[p] 𝔹 := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p]) (RingHom.ext fun x => ?_)
    simp only [RingHom.comp_apply, RingHom.coe_coe, galBdR_apply]
    have hx : algebraMap ℤ_[p] ℚ_[p] x = (x : ℚ_[p]) := rfl
    rw [hx, IsPerfectoidField.algebraMap_padic_coe, gal_smul_wittToBDeRhamPlus,
      gal_smul_padicIntToWitt]
  have := RingHom.congr_fun h q
  simpa only [RingHom.comp_apply, RingHom.coe_coe, galBdR_apply] using this
end GroundTheory.PAdicHodge
