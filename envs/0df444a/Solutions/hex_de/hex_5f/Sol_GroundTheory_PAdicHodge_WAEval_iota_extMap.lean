-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAEval.iota_extMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:51:10.597768+00:00
-- url     : https://prove2.me/submissions/eabad20a-002e-4220-b53c-67ddd2d4d329

import Mathlib
import Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_5c.hex_c6.Def_GroundTheory_PAdicHodge_BStPeriod
import Definitions.hex_8c.hex_21.Def_GroundTheory_PAdicHodge_ACrisBdR
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Theorems.hex_e4.hex_21.Thm_GroundTheory_PAdicHodge_WAEval_extMap_awayToExt
import Theorems.hex_24.hex_4e.Thm_GroundTheory_PAdicHodge_WAEval_extMap_mem_pow
import Theorems.hex_dd.hex_8b.Thm_GroundTheory_PAdicHodge_gal_smul_bdR_def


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
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace GroundTheory.PAdicHodge.WAEval
theorem _root_.solution (hρ : (p : ℝ)⁻¹ < ρ) (σ : Gal(PadicAlgCl p/K)) (x : (𝓣).RobbaExt ρ) :
    iota p hρ ((galIso σ).extMap ρ x) = σ • iota p hρ x := by
  refine evalB_ext fun m => ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (evalB ℂ_[p] p m (iota p hρ x))
  rw [gal_smul_bdR_def, evalB_galBdRHom, ← ha, galQuot_mk, evalB_iota_eq_mk_iff,
    ← extMap_awayToExt, ← map_sub]
  exact extMap_mem_pow σ ((evalB_iota_eq_mk_iff hρ).1 ha.symm)
end GroundTheory.PAdicHodge.WAEval
