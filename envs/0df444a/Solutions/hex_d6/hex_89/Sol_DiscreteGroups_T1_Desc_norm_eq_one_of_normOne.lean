-- Prove2me | solution 1 for DiscreteGroups.T1.Desc.norm_eq_one_of_normOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:20:55.433478+00:00
-- url     : https://prove2.me/submissions/f94811f5-1950-4e3d-9407-b9759c5150d8

import Mathlib
import Definitions.hex_98.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_DescentOfLocalGlobalInputs
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
import Definitions.hex_75.hex_83.Def_GroundTheory_GlobalFields_IdeleGroups_NormOneCompact
import Definitions.hex_56.hex_20.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_UnitOf
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_a1.hex_66.Thm_GlobalTheory_JHMult_Step_not_le
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.Desc
variable {E : Type} [Field E] [NumberField E]
namespace DiscreteGroups.T1.Desc
theorem _root_.solution (χ : (AdeleRing (𝓞 E) E)ˣ →* ℂˣ) (hc : Continuous χ)
    (hd : ∀ k : Eˣ, χ (Units.map (algebraMap E (AdeleRing (𝓞 E) E)).toMonoidHom k) = 1)
    {x : (AdeleRing (𝓞 E) E)ˣ} (hx : x ∈ GroundTheory.Global.IdeleGroup.normOneSubgroup E) :
    ‖((χ x : ℂˣ) : ℂ)‖ = 1 := by
  obtain ⟨D, hD, -, hxD⟩ := GroundTheory.Global.IdeleGroup.exists_isCompact_normOneSubgroup E
  have hcont : Continuous fun y : (AdeleRing (𝓞 E) E)ˣ => ‖((χ y : ℂˣ) : ℂ)‖ :=
    (Units.continuous_val.comp hc).norm
  obtain ⟨M, hM⟩ := hD.exists_bound_of_continuousOn hcont.continuousOn
  have hb : ∀ y ∈ GroundTheory.Global.IdeleGroup.normOneSubgroup E, ‖((χ y : ℂˣ) : ℂ)‖ ≤ M := by
    intro y hy
    obtain ⟨k, hk⟩ := hxD y hy
    have h := hM _ hk
    have e : χ (GroundTheory.Global.IdeleGroup.diagonal E k * y) = χ y := by
      rw [map_mul, show χ (GroundTheory.Global.IdeleGroup.diagonal E k) = 1 from hd k, one_mul]
    rw [e, Real.norm_of_nonneg (norm_nonneg _)] at h
    exact h
  have key : ∀ y ∈ GroundTheory.Global.IdeleGroup.normOneSubgroup E, ‖((χ y : ℂˣ) : ℂ)‖ ≤ 1 := by
    intro y hy
    by_contra h
    replace h := not_le.1 h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M h
    have h2 := hb (y ^ n) (pow_mem hy n)
    rw [map_pow, Units.val_pow_eq_pow_val, norm_pow] at h2
    linarith
  have h1 := key x hx
  have h2 := key x⁻¹ (inv_mem hx)
  rw [map_inv, Units.val_inv_eq_inv_val, norm_inv] at h2
  have hpos : 0 < ‖((χ x : ℂˣ) : ℂ)‖ := norm_pos_iff.2 (Units.ne_zero _)
  have h3 : 1 ≤ ‖((χ x : ℂˣ) : ℂ)‖ := by
    by_contra h
    replace h := not_le.1 h
    have : 1 < ‖((χ x : ℂˣ) : ℂ)‖⁻¹ := (one_lt_inv₀ hpos).2 h
    linarith
  linarith
end DiscreteGroups.T1.Desc
