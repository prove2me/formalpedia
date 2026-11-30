-- Prove2me | solution 1 for GlobalTheory.SUCount.covolume_le_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:10:27.549257+00:00
-- url     : https://prove2.me/submissions/7e6de10d-a760-4684-b7a0-b6cf76a676c7

import Mathlib
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstMeasurableSpaceRealSU
import Definitions.hex_2a.hex_82.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__NotIsSRepsEmpty_62b898542024610c
import Definitions.hex_f9.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRepsModKM
import Definitions.hex_a7.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeRealCompletion
import Definitions.hex_e4.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCongruenceIffCompletion
import Definitions.hex_85.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInvertibleUnitaryAdelicMatrixOfRationalUnitary
import Definitions.hex_64.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsFundamentalDomainAndQuotMeasureEq
import Definitions.hex_f3.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SignatureUnitaryLatticeFamily
import Theorems.hex_1a.hex_e6.Thm_GlobalTheory_SUCount_covolume_le_of_covers
import Theorems.hex_0a.hex_19.Thm_GlobalTheory_SUCount_coe_toAd
import Theorems.hex_07.hex_ff.Thm_GlobalTheory_SUCount_sEquiv_iff
import Theorems.hex_1f.hex_ab.Thm_GlobalTheory_SUCount_conj_mem_congSU
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_51.Thm_GlobalTheory_SUVol_embGL_mem_realSU
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SUCount
open GlobalTheory.UCls.Model GlobalTheory.SUVol.TamModel
open scoped Pointwise nonZeroDivisors TensorProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
open Classical
namespace GlobalTheory.SUCount
theorem _root_.solution {Ψ : Finset (E →+* ℂ)} {G : Matrix (Fin r) (Fin r) E} {L : Set (Fin r → E)} {M : ℕ}
    (μ : Measure (realSU Ψ G)) [μ.IsMulLeftInvariant]
    (A : Finset (Matrix (Fin r) (Fin r) (RA (maximalRealSubfield E) E)))
    (hA : ∀ g, IsKM (IsCMField.complexConj E) G L 1 g → g.det = 1 → ∃ a ∈ A,
      IsKM (IsCMField.complexConj E) G L 1 a ∧ a.det = 1 ∧
        ∃ k, IsKM (IsCMField.complexConj E) G L M k ∧ g = a * k)
    {s t : Matrix (Fin r) (Fin r) (RA (maximalRealSubfield E) E)} (hs : IsSA G s) (ht : IsSA G t)
    (hts : SEquiv G L 1 t s) (Δ : Subgroup (GL (Fin r) E))
    (hΔ : ∀ δ ∈ ratSU G, IsKM (IsCMField.complexConj E) G L M
      (s⁻¹ * ratM (maximalRealSubfield E) (δ : Matrix (Fin r) (Fin r) E) * s) → δ ∈ Δ)
    {D : Set (realSU Ψ G)} (hD : MeasurableSet D)
    (hc : ∀ x, ∃ g : inReal Ψ G (ratStab G L t), g • x ∈ D) :
    covolume (inReal Ψ G Δ) (realSU Ψ G) μ ≤ ∑ _a ∈ A.filter (fun a => SEquiv G L M (t * a) s), μ D := by
  obtain ⟨s, rfl⟩ := (Matrix.isUnit_iff_isUnit_det s).2 hs.1.1
  obtain ⟨t, rfl⟩ := (Matrix.isUnit_iff_isUnit_det t).2 ht.1.1
  obtain ⟨δ, hδ, κ, hκ, hsδ⟩ := (sEquiv_iff _ _).1 hts
  let e : ratSU G →* realSU Ψ G :=
    ((embGL Ψ r).comp (ratSU G).subtype).codRestrict _ fun γ => embGL_mem_realSU Ψ G γ.1 γ.2.1 γ.2.2
  have hγ : ∀ a : Matrix (Fin r) (Fin r) (RA (maximalRealSubfield E) E), ∃ γ : ratSU G,
      ∀ a' : GL (Fin r) (RA (maximalRealSubfield E) E), a = a' → SEquiv G L M (t * a) s →
        ∃ k ∈ congSU G L M, s = toAd E r γ * (t * a') * k := by
    intro a
    by_cases h : ∃ a' : GL (Fin r) (RA (maximalRealSubfield E) E), a = a' ∧ SEquiv G L M (t * a) s
    · obtain ⟨a', rfl, h⟩ := h
      obtain ⟨γ, hγ, k, hk, e⟩ := (sEquiv_iff (t * a') s).1 h
      refine ⟨⟨γ, hγ⟩, fun a'' ha _ => ⟨k, hk, ?_⟩⟩
      rw [← Units.ext ha]; exact e
    · exact ⟨1, fun a' h1 h2 => absurd ⟨a', h1, h2⟩ h⟩
  choose γ hγ using hγ
  haveI : Countable (inReal Ψ G Δ) := by
    haveI : Countable E := Countable.of_equiv _ (Module.finBasis ℚ E).equivFun.toEquiv.symm
    haveI : Countable (Matrix (Fin r) (Fin r) E) := inferInstanceAs (Countable (Fin r → Fin r → E))
    haveI : Countable (GL (Fin r) E) :=
      Function.Injective.countable (f := (Units.val : GL (Fin r) E → _)) fun _ _ h => Units.ext h
    have : ((inReal Ψ G Δ : Subgroup (realSU Ψ G)) : Set (realSU Ψ G)).Countable := by
      refine ((Set.countable_range (embGL Ψ r)).preimage Subtype.val_injective).mono fun g hg => ?_
      obtain ⟨δ, -, hδ⟩ := Subgroup.mem_map.1 (Subgroup.mem_subgroupOf.1 hg)
      exact ⟨δ, hδ⟩
    exact this.to_subtype
  refine (covolume_le_of_covers μ (B := ⋃ a ∈ A.filter (fun a => SEquiv G L M (t * a) s), e (γ a) • D)
    (Finset.measurableSet_biUnion _ fun a _ => hD.const_smul _) fun x => ?_).trans
    ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun a _ => (measure_smul μ _ _).le))
  obtain ⟨g, hg⟩ := hc ((e ⟨δ, hδ⟩)⁻¹ * x)
  obtain ⟨β, hβ, eβ⟩ := Subgroup.mem_map.1 (Subgroup.mem_subgroupOf.1 g.2)
  have hβ' : β ∈ ratSU G := ⟨hβ.1, hβ.2.1⟩
  have hg' : (g : realSU Ψ G) = e ⟨β, hβ'⟩ := Subtype.ext eβ.symm
  have h1 := mul_mem (conj_mem_congSU ht hβ) hκ
  obtain ⟨a, haA, ha, ha1, k, hk, eak⟩ := hA _ h1.1 h1.2
  obtain ⟨a, rfl⟩ := (Matrix.isUnit_iff_isUnit_det a).2 ha.1.1
  obtain ⟨k, rfl⟩ := (Matrix.isUnit_iff_isUnit_det k).2 hk.1.1
  have eak' : t⁻¹ * toAd E r β * t * κ = a * k := Units.ext eak
  have hk' : k ∈ congSU G L M := by
    refine ⟨hk, ?_⟩
    have := h1.2
    rwa [eak, det_mul, ha1, one_mul] at this
  have hsa : s = toAd E r (δ * β⁻¹) * (t * a) * k := by
    rw [hsδ, map_mul, map_inv, eq_mul_inv_iff_mul_eq.2 eak'.symm]; group
  have hP : SEquiv G L M (t.1 * a.1) s.1 :=
    (sEquiv_iff (t * a) s).2 ⟨_, mul_mem hδ (inv_mem hβ'), k, hk', hsa⟩
  obtain ⟨k', hk'', hsk⟩ := hγ a a rfl hP
  set h : ratSU G := γ a * ⟨β, hβ'⟩ * (⟨δ, hδ⟩ : ratSU G)⁻¹ with hh
  have hhΔ : h.1 ∈ Δ := by
    refine hΔ _ h.2 ?_
    have e1 : s⁻¹ * toAd E r h.1 * s = k'⁻¹ * k := by
      have e2 : toAd E r h.1 = toAd E r (γ a) * (toAd E r (δ * β⁻¹))⁻¹ := by
        rw [← map_inv, ← map_mul, hh]; congr 1; simp [mul_assoc]
      rw [e2]
      calc _ = s⁻¹ * (toAd E r (γ a) * (toAd E r (δ * β⁻¹))⁻¹) * (toAd E r (δ * β⁻¹) * (t * a) * k) := by
            rw [← hsa]
        _ = s⁻¹ * (toAd E r (γ a) * (t * a) * k') * k'⁻¹ * k := by group
        _ = _ := by rw [← hsk]; group
    rw [← Matrix.coe_units_inv, ← coe_toAd, ← Units.val_mul, ← Units.val_mul, e1]
    exact (mul_mem (inv_mem hk'') hk').1
  refine ⟨⟨e h, Subgroup.mem_subgroupOf.2 ⟨h.1, hhΔ, rfl⟩⟩, ?_⟩
  refine Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨haA, hP⟩)) ⟨_, hg, ?_⟩
  simp only [Subgroup.smul_def, smul_eq_mul, hg', hh, map_mul, map_inv, mul_assoc]
end GlobalTheory.SUCount
