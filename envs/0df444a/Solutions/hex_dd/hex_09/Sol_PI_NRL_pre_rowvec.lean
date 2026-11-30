-- Prove2me | solution 1 for PI.NRL.pre_rowvec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:40:22.626928+00:00
-- url     : https://prove2.me/submissions/0823e663-2f25-4aee-8521-125daeff22b6

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_a0.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_GlobalDual
import Definitions.hex_e5.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_PreRowvec
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ff.hex_4e.Thm_PI_NRL_coe_cj
import Theorems.hex_1a.hex_4f.Thm_PI_NRL_hT_cj_left
import Theorems.hex_53.hex_2c.Thm_PI_NRL_herm_eq
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] PI.NRL.coe_cj
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.NRL
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace PI.NRL
theorem _root_.solution (Λ : Submodule (𝓞 E) S.V) (hint : IntLat Λ) (Tn : ℕ) (F : LFlag S r ((Tn : ℕ) : E))
    (hz : F.fl.z ∈ Λ) (g : 𝓞 E)
    (hdual : ∀ c : Fin r, ∃ y ∈ Λ, (∀ i, i ≠ c → S.hT y (F.fl.e i) = 0) ∧
      ∃ q : 𝓞 E, S.hT y (F.fl.e c) = ((1 + g * q : 𝓞 E) : E))
    (hTg : ∃ x y : 𝓞 E, x * (Tn : 𝓞 E) + y * g = 1) (a : Fin r) (t : Fin (r + 1) → 𝓞 E) :
    ∃ v ∈ Λ, (∀ i, i ≤ a → S.hT v (F.fl.e i) = 0) ∧
      ∀ c, Fin.castSucc a < c → ∃ q : 𝓞 E, S.hT v (frame F c) = ((t c + g * q : 𝓞 E) : E) := by
  choose y hy h0 q hq using hdual
  let v₀ : S.V := ∑ c : Fin r, (if a < c then cj (t c.castSucc) else 0) • y c
  have hv₀ : v₀ ∈ Λ := Λ.sum_mem fun c _ => Λ.smul_mem _ (hy c)
  have hv0e : ∀ i, S.hT v₀ (F.fl.e i) =
      if a < i then (t i.castSucc : E) * ((1 + g * q i : 𝓞 E) : E) else 0 := by
    intro i
    rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single i]
    · by_cases hai : a < i
      · rw [if_pos hai, if_pos hai, hT_cj_left, hq]
      · rw [if_neg hai, if_neg hai, zero_smul, map_zero, LinearMap.zero_apply]
    · intro c _ hci
      by_cases hac : a < c
      · rw [if_pos hac, hT_cj_left, h0 c i (Ne.symm hci), mul_zero]
      · rw [if_neg hac, zero_smul, map_zero, LinearMap.zero_apply]
    · intro h; exact absurd (Finset.mem_univ i) h
  obtain ⟨ζ, hζ⟩ := hint v₀ hv₀ F.fl.z hz
  obtain ⟨x, y', hxy⟩ := hTg
  have hxyE : (x : E) * (Tn : E) + (y' : E) * (g : E) = 1 := by
    have := congrArg (fun o : 𝓞 E => (o : E)) hxy
    simpa using this
  let m : 𝓞 E := x * (ζ - t (Fin.last r))
  let v : S.V := v₀ + cj m • F.fl.z
  have hze : ∀ i, S.hT F.fl.z (F.fl.e i) = 0 := by
    intro i; rw [herm_eq, F.fl.z_orth i, star_zero]
  have hve : ∀ i, S.hT v (F.fl.e i) = S.hT v₀ (F.fl.e i) := by
    intro i; simp only [v, map_add, LinearMap.add_apply, hT_cj_left, hze, mul_zero, add_zero]
  refine ⟨v, Λ.add_mem hv₀ (Λ.smul_mem _ hz), fun i hi => ?_, fun c hc => ?_⟩
  · rw [hve, hv0e, if_neg (not_lt.mpr hi)]
  · induction c using Fin.lastCases with
    | last =>
      refine ⟨y' * (ζ - t (Fin.last r)), ?_⟩
      have hfz : frame F (Fin.last r) = F.fl.z := by simp [frame, FlagG.fvec]
      rw [hfz]
      simp only [v, map_add, LinearMap.add_apply, hT_cj_left, F.fl.z_norm, hζ, m]
      push_cast
      linear_combination (-((ζ : E) - (t (Fin.last r) : E))) * hxyE
    | cast i =>
      have hai : a < i := Fin.castSucc_lt_castSucc_iff.mp hc
      refine ⟨t i.castSucc * q i, ?_⟩
      have hfi : frame F (Fin.castSucc i) = F.fl.e i := by simp [frame, FlagG.fvec]
      rw [hfi, hve, hv0e, if_pos hai]
      push_cast; ring
end PI.NRL
