-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAEval.exists_lift_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:23:17.29748+00:00
-- url     : https://prove2.me/submissions/d6dfd7a6-725d-4f97-a934-82e64ecd3d6f

import Mathlib
import Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_5c.hex_c6.Def_GroundTheory_PAdicHodge_BStPeriod
import Definitions.hex_8c.hex_21.Def_GroundTheory_PAdicHodge_ACrisBdR
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Theorems.hex_4b.hex_97.Thm_GroundTheory_PAdicHodge_WAEval_inverse_p_radius_eq_ptRadIoc
import Theorems.hex_6b.hex_9e.Thm_GroundTheory_PAdicHodge_WAEval_extNorm_awayToExt_algebraMap_le
import Theorems.hex_2f.hex_e9.Thm_GroundTheory_PAdicHodge_WAEval_extNorm_natCast_p
import Theorems.hex_06.hex_ca.Thm_GroundTheory_PAdicHodge_TeichLift_norm_ptEval_le
import Theorems.hex_4e.hex_4d.Thm_GroundTheory_PAdicHodge_TeichLift_ptEval_eq_zero_iff
import Theorems.hex_08.hex_a2.Thm_GroundTheory_PAdicHodge_WittTilt_incl_mem_int
import Theorems.hex_00.hex_66.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_extNorm__Ext_453bf0b07e8f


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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAEval
open _root_.WittVector WittTilt PhiGamma TeichLift UniformSpace IsPerfectoidField Laurent
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔍" => RingHom.ker (fontaineThetaInvertP (normInteger ℂ_[p]) p)
local notation "θ" => fontaineTheta (normInteger ℂ_[p]) p
variable {ρ : Set.Ioo (0 : ℝ) 1}
namespace GroundTheory.PAdicHodge.WAEval
theorem _root_.solution (hρ : (p : ℝ)⁻¹ < ρ) {w : (𝓣).RobbaExt ρ}
    (hw : (𝓣).extNorm ρ (inversePRadius p hρ) w ≤ 1) :
    ∃ (l : AInf ℂ_[p] p) (w' : (𝓣).RobbaExt ρ),
      w = awayToExt p ρ (algebraMap _ 𝔸 l) + (𝓣).ξExt (xi p) ρ * w' ∧
      (𝓣).extNorm ρ (inversePRadius p hρ) ((p : (𝓣).RobbaExt ρ) * w') ≤ 1 := by
  have hv : ‖(𝓣).ptEval isPrimOne_xi (ptRad_xi_le hρ) w‖ ≤ 1 := by
    refine ((𝓣).norm_ptEval_le isPrimOne_xi (ptRad_xi_le hρ) w).trans ?_
    rw [← inverse_p_radius_eq_ptRadIoc]; exact hw
  obtain ⟨q, hq⟩ := (𝓣).exists_toUntiltField_eq isPrimOne_xi hv
  obtain ⟨Y, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨l, hl⟩ := Y.2
  have hY : Y = ⟨incl ℂ_[p] p l, incl_mem_int l⟩ := Subtype.ext hl.symm
  have h0 : (𝓣).ptEval isPrimOne_xi (ptRad_xi_le hρ) (w - awayToExt p ρ (algebraMap _ 𝔸 l)) = 0 := by
    rw [map_sub, ptEval_awayToExt, thetaXi_algebraMap, ← hY]
    exact sub_eq_zero.2 hq.symm
  obtain ⟨w', hw'⟩ := ((𝓣).ptEval_eq_zero_iff isPrimOne_xi (ptRad_xi_le hρ) _).1 h0
  refine ⟨l, w', by rw [← hw', add_sub_cancel], ?_⟩
  have hN : (𝓣).extNorm ρ (inversePRadius p hρ) ((𝓣).ξExt (xi p) ρ * w') ≤ 1 := by
    rw [← hw', sub_eq_add_neg]
    refine ((𝓣).extNorm_add_le _ _ _).trans (max_le hw ?_)
    rw [(𝓣).extNorm_neg]
    exact extNorm_awayToExt_algebraMap_le hρ l
  rw [(𝓣).extNorm_mul, (𝓣).extNorm_ξExt isPrimOne_xi] at hN
  rw [(𝓣).extNorm_mul, extNorm_natCast_p]
  have e : max ((𝓣).ptRad (xi p)) ((inversePRadius p hρ : Set.Ioc (0 : ℝ) ρ) : ℝ) = (p : ℝ)⁻¹ := by
    rw [ptRad_xi]; exact max_self _
  rwa [e] at hN
end GroundTheory.PAdicHodge.WAEval
