-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.annMap_acrisToAnn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T00:09:52.983201+00:00
-- url     : https://prove2.me/submissions/7b1938c5-f7e5-48cd-8f49-27ed3c220c0e

import Mathlib
import Definitions.hex_7f.hex_ab.Def_GroundTheory_PAdicHodge_WAFracAnnCris
import Definitions.hex_18.hex_84.Def_GroundTheory_PAdicHodge_AnnNormAcrisToAnnPosBig
import Theorems.hex_4b.hex_05.Thm_GroundTheory_PAdicHodge_WAFrac_annMap_awayToAnn
import Theorems.hex_9b.hex_28.Thm_GroundTheory_PAdicHodge_WAFrac_galCris_sub_mem
import Theorems.hex_db.hex_04.Thm_GroundTheory_PAdicHodge_ACris_coe_gal_smul_zero
import Theorems.hex_0b.hex_b4.Thm_GroundTheory_PAdicHodge_TeichLift_TeichIso_annNorm_annMap
import Theorems.hex_1b.hex_c5.Thm_GroundTheory_PAdicHodge_WAFrac_annNorm_acrisToAnn_sub_le
import Theorems.hex_30.hex_a3.Thm_GroundTheory_PAdicHodge_WAFrac_eq_acrisToAnn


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
open GroundTheory.PAdicHodge.WAFrac
open Laurent Filter Topology UniformSpace
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
variable {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)} (hσ : (p : ℝ)⁻¹ ≤ σ0)
set_option maxHeartbeats 1600000
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution (σ : Gal(PadicAlgCl p/K)) (a : ACris ℂ_[p] p) :
    (galIso σ).annMap (acrisToAnn hσ a) = acrisToAnn hσ (galCris σ a) := by
  refine eq_acrisToAnn hσ fun N => ⟨σ • acrisApprox a N, galCris_sub_mem σ (acrisApprox_spec a N),
    fun r => ?_⟩
  rw [coe_gal_smul_zero, ← annMap_awayToAnn, ← map_sub, TeichLift.TeichIso.annNorm_annMap]
  exact (annNorm_acrisToAnn_sub_le hσ a (acrisApprox_spec a N) r).trans
    (pow_le_pow_left₀ (rad_pos' r).le r.2.2 N)
end GroundTheory.PAdicHodge.WAFrac
