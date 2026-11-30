-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.uniq_psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:48:05.800039+00:00
-- url     : https://prove2.me/submissions/ed64a9ae-4f3e-4097-9840-4212e539a29e

import Definitions.hex_21.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_IsDSSigLam
import Definitions.hex_12.hex_64.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PuniqSmoothAddSmul
import Definitions.hex_eb.hex_77.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigLamEquivData
import Theorems.hex_3b.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_puniq_psi_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6e.hex_49.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_add
import Theorems.hex_1b.hex_02.Thm_PI_UnitaryGroupMassFormula_PolyCoef_Sep_add
import Theorems.hex_2c.hex_79.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_add
import Theorems.hex_c7.hex_70.Thm_ReciprocityTheory_ChartRestriction_DS_puniq_casimirV_lin
import Theorems.hex_27.hex_bc.Thm_ReciprocityTheory_ChartRestriction_DS_puniq_memLp_haar
import Theorems.hex_d0.hex_c1.Thm_ReciprocityTheory_ChartRestriction_DS_puniq_schur
import Theorems.hex_5b.hex_65.Thm_ReciprocityTheory_ChartRestriction_DS_puniq_smooth_add_smul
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
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)}
  {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)} {v₀ : T.V}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hgap : StdGap ε lam) (hP : IsPsiFor ε lam T Ψ) (hv₀ : v₀ ≠ 0) (F : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)) (hFs : S7.SmoothOnGV ε F)
    (hF2 : MemLp (fun g : Formalism.REAL.UJ ε => F (Formalism.MainNotions.S.umat g)) 2 (Formalism.REAL.muG ε))
    (hFK : ∀ (k₁ k₂ : S7.KG ε) (g : Matrix (Fin n) (Fin n) ℂ), inUJ ε g →
      F (S7.toMK k₁ * g * S7.toMK k₂) = T.op k₁ * F g * T.op k₂)
    (hFc : ∀ g, inUJ ε g → S7.casimirV ε F g = ((casVal lam : ℝ) : ℂ) • F g) :
    ∃ c : ℂ, ∀ g ∈ UJset ε, F g = c • Ψ g := by
  have h1 : inUJ ε 1 := by
    show (1 : Matrix (Fin n) (Fin n) ℂ)ᴴ * Jm ε * 1 = Jm ε
    simp
  have hk1 : S7.toMK (1 : S7.KG ε) = 1 := rfl
  have ho : T.op 1 = 1 := by simp [S7.KType.op]
  have hcomm : ∀ (k : S7.KG ε) (v : T.V), F 1 (T.op k v) = T.op k (F 1 v) := by
    intro k v
    have e1 := hFK k 1 1 h1
    have e2 := hFK 1 k 1 h1
    simp only [hk1, ho, mul_one, one_mul] at e1 e2
    have := congrArg (fun B : T.V →L[ℂ] T.V => B v) (e2.symm.trans e1)
    simpa only [ContinuousLinearMap.mul_apply] using this
  obtain ⟨c, hc⟩ := puniq_schur T (F 1 : T.V →L[ℂ] T.V).toLinearMap hcomm
  have hF1 : F 1 = c • 1 := ContinuousLinearMap.ext fun v => by
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]
    exact hc v
  have hP' : IsPsiFor ε lam T (fun g => F g + (1 - c) • Ψ g) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k₁ k₂ g hg
      simp only [hFK _ _ _ hg, hP.1 _ _ _ hg, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    · show F 1 + (1 - c) • Ψ 1 = 1
      rw [hF1, hP.2.1, ← add_smul]
      simp
    · exact puniq_smooth_add_smul hFs hP.2.2.1 (1 - c)
    · intro g hg
      rw [puniq_casimirV_lin hFs hP.2.2.1 (1 - c) hg, hFc g hg, hP.2.2.2.1 g hg, smul_add,
        smul_comm ((casVal lam : ℝ) : ℂ) (1 - c)]
    · intro μ hμ
      exact (puniq_memLp_haar F hF2 μ hμ).add ((hP.2.2.2.2 μ hμ).const_smul (1 - c))
  refine ⟨c, fun g hg => ?_⟩
  have e := puniq_psi_eq hgap hP hP' hv₀ g hg
  have e' : F g + (1 - c) • Ψ g = Ψ g := e
  calc F g = (F g + (1 - c) • Ψ g) - (1 - c) • Ψ g := by abel
    _ = Ψ g - (1 - c) • Ψ g := by rw [e']
    _ = c • Ψ g := by rw [sub_smul, one_smul]; abel
end ReciprocityTheory.ChartRestriction.DS
