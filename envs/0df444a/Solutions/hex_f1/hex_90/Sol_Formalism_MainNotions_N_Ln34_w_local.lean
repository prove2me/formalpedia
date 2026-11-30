-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.w_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:22:37.518194+00:00
-- url     : https://prove2.me/submissions/6adabc23-5221-4f20-9afc-156bccfb249d

import Definitions.hex_4e.hex_75.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantUniformizer
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_92.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfB
import Definitions.hex_37.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrobPiNPf
import Definitions.hex_1e.hex_f6.Def_Formalism_PadicSubsetSums_StableGradedCounts_ARCReuse
import Definitions.hex_d8.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_WLocal
import Theorems.hex_c9.hex_24.Thm_Formalism_MainNotions_N_Ln34_w_coker
import Theorems.hex_ba.hex_eb.Thm_Formalism_MainNotions_N_Ln34_w_grad
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_44.hex_79.Thm_Formalism_MainNotions_LiftingTheory_unit_mul_pi_pow_left_cancel
import Theorems.hex_05.hex_01.Thm_Formalism_MainNotions_N_Ln34_gradNPf_tf
import Theorems.hex_40.hex_ce.Thm_Formalism_MainNotions_N_Ln34_map_letA_smul
import Theorems.hex_84.hex_37.Thm_Formalism_MainNotions_N_Ln34_mem_NcS
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_e3.hex_58.Thm_P2M_Formalism_MainNotions_N_Ln34__D_letE_6197570e5e3b
import Theorems.hex_b3.hex_cc.Thm_P2M_Formalism_MainNotions_N_Ln34_gradNPf__D_smul_fd9c134e926d
import Theorems.hex_bc.hex_4f.Thm_P2M_Formalism_MainNotions_N_Ln34_gradNPf_f__c0fbb1a9ec3e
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
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution [IsDomain O] (T₁ T₂ : LocLat G Qp LL O) (F : LatHom T₁.L T₂.L) (π' f t : LetA O n)
    (c₀ d : O) (s' : ℕ) (w : (LetA O n)ˣ) (hw : π' = (w : LetA O n) * letπ ^ s') (hπA : π' ∈ W.AΔ)
    (hπΔ : ∀ δ ∈ W.DelF, W.γA δ π' = π') (hEE : IsUnit (algebraMap (LetA O n) W.EE π'))
    (hf : W.γA W.gam π' = π' * f) (ht : f - algebraMap O (LetA O n) c₀ = π' * t)
    (hγ₁ : ∀ y ∈ W.NΔ T₁, ∃ e ∈ W.N T₁, W.γD T₁ W.gam y - y = π' • e)
    (hγ₂ : ∀ y ∈ W.NΔ T₂, ∃ e ∈ W.N T₂, W.γD T₂ W.gam y - y = π' • e)
    (a : ℕ) (hW1 : ∀ c : ZMod n, ∀ y ∈ NcS W T₂ c, ∃ x ∈ NcS W T₁ c, W.map F x = π' ^ a • y)
    (hd : ∀ k ∈ Finset.range (2 * a),
      (∏ m ∈ (Finset.range (2 * a)).erase k, (c₀ ^ k - c₀ ^ m)) ∣ d) (hd0 : d ≠ 0) :
    ∀ c : ZMod n, ∀ y ∈ NcS W T₂ c, ∃ x ∈ NcS W T₁ c, W.map F x = d • y := by
  intro c y hy
  have hfΔ : f ∈ W.AΔ := gradNPf_fΔ W s' w π' f hw hπΔ hf
  have htΔ : t ∈ W.AΔ := fun δ hδ => by
    apply Formalism.MainNotions.LiftingTheory.unit_mul_pi_pow_left_cancel w s'
    rw [← hw]
    have h := congrArg (W.γA δ) ht
    rw [map_sub, map_mul, hfΔ δ hδ, AlgHom.commutes, hπΔ δ hδ] at h
    rw [← h, ht]
  have htf : ∀ i : ℕ, ∃ ti ∈ W.AΔ, f ^ i = algebraMap O (LetA O n) c₀ ^ i + π' * ti := by
    intro i
    induction i with
    | zero => exact ⟨0, W.AΔ.zero_mem, by simp⟩
    | succ i ih =>
      obtain ⟨ti, hti, e⟩ := ih
      refine ⟨algebraMap O (LetA O n) c₀ ^ i * t + ti * algebraMap O (LetA O n) c₀ + π' * ti * t,
        W.AΔ.add_mem (W.AΔ.add_mem (W.AΔ.mul_mem (W.AΔ.pow_mem (W.AΔ.algebraMap_mem _) _) htΔ)
          (W.AΔ.mul_mem hti (W.AΔ.algebraMap_mem _))) (W.AΔ.mul_mem (W.AΔ.mul_mem hπA hti) htΔ), ?_⟩
      have hf' : f = algebraMap O (LetA O n) c₀ + π' * t := by linear_combination ht
      rw [pow_succ, e, hf']
      ring
  have hNcγ : ∀ (T : LocLat G Qp LL O), ∀ z ∈ NcS W T c, W.γD T W.gam z ∈ NcS W T c := by
    intro T z hz
    obtain ⟨hzN, hzΔ, hzl⟩ := (mem_NcS W T c z).1 hz
    exact (mem_NcS W T c _).2 ⟨W.N_Γ T _ z hzN,
      fun δ hδ => by rw [← W.γD_mul, mul_comm, W.γD_mul, hzΔ δ hδ], by rw [← γD_letE, hzl]⟩
  have hNcA : ∀ (T : LocLat G Qp LL O), ∀ b ∈ W.AΔ, ∀ z ∈ NcS W T c, b • z ∈ NcS W T c := by
    intro T b hb z hz
    obtain ⟨hzN, hzΔ, hzl⟩ := (mem_NcS W T c z).1 hz
    exact (mem_NcS W T c _).2 ⟨(W.N T).smul_mem b hzN,
      fun δ hδ => by rw [gradNPf_γD_smul, hb δ hδ, hzΔ δ hδ], by rw [smul_comm, hzl]⟩
  have hNc1 : ∀ (T : LocLat G Qp LL O),
      (∀ y ∈ W.NΔ T, ∃ e ∈ W.N T, W.γD T W.gam y - y = π' • e) →
      ∀ z ∈ NcS W T c, ∃ z' ∈ NcS W T c, W.γD T W.gam z - z = π' • z' := by
    intro T hγT z hz
    obtain ⟨hzN, hzΔ, hzl⟩ := (mem_NcS W T c z).1 hz
    obtain ⟨e, he, hee⟩ := hγT z ⟨hzN, hzΔ⟩
    refine ⟨e, (mem_NcS W T c e).2 ⟨he, fun δ hδ => ?_, ?_⟩, hee⟩
    · rw [← sub_eq_zero]
      apply gradNPf_tf W T π' hEE
      have h1 : W.γD T δ (π' • e) = π' • W.γD T δ e := by rw [gradNPf_γD_smul, hπΔ δ hδ]
      have h2 : W.γD T δ (W.γD T W.gam z - z) = W.γD T W.gam z - z := by
        rw [map_sub, ← W.γD_mul, mul_comm, W.γD_mul, hzΔ δ hδ]
      rw [smul_sub, ← h1, ← hee, h2, sub_self]
    · rw [← sub_eq_zero]
      apply gradNPf_tf W T π' hEE
      have h3 : (letE c : LetA O n) • (W.γD T W.gam z - z) = W.γD T W.gam z - z := by
        rw [smul_sub, ← γD_letE, hzl]
      rw [smul_sub, smul_comm, ← hee, h3, sub_self]
  let ϖ : Module.End O (W.DD T₂) := (Formalism.MainNotions.DeltaInvariantLattices.smulA W T₂ π').restrictScalars O
  have hϖ1 : ∀ z, ϖ z = π' • z := fun z => rfl
  have hϖ : ∀ (i : ℕ) (z : W.DD T₂), (ϖ ^ i) z = π' ^ i • z := by
    intro i
    induction i with
    | zero => intro z; simp
    | succ i ih => intro z; rw [pow_succ', Module.End.mul_apply, ih, hϖ1, smul_smul, ← pow_succ']
  set N' : Submodule O (W.DD T₂) := (NcS W T₁ c).map ((W.map F).restrictScalars O) with hN'
  have hmem : ∀ z, z ∈ N' ↔ ∃ x ∈ NcS W T₁ c, W.map F x = z := fun z => by
    rw [hN', Submodule.mem_map]; rfl
  have hXγ : ∀ z ∈ N', W.γD T₂ W.gam z ∈ N' := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := (hmem z).1 hz
    exact (hmem _).2 ⟨_, hNcγ T₁ x hx, W.map_γ F _ x⟩
  have hXA : ∀ b ∈ W.AΔ, ∀ z ∈ N', b • z ∈ N' := by
    intro b hb z hz
    obtain ⟨x, hx, rfl⟩ := (hmem z).1 hz
    exact (hmem _).2 ⟨_, hNcA T₁ b hb x hx, map_letA_smul W T₁ F b x⟩
  have hX1 : ∀ z ∈ N', ∃ z' ∈ N', W.γD T₂ W.gam z - z = π' • z' := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := (hmem z).1 hz
    obtain ⟨x', hx', hxe⟩ := hNc1 T₁ hγ₁ x hx
    refine ⟨W.map F x', (hmem _).2 ⟨x', hx', rfl⟩, ?_⟩
    rw [← W.map_γ, ← map_sub, hxe, map_letA_smul]
  have hinj : Function.Injective ϖ := by
    intro z z' h
    have h0 : π' • z = π' • z' := h
    have h' : π' • (z - z') = 0 := by rw [smul_sub, h0, sub_self]
    exact sub_eq_zero.1 (gradNPf_tf W T₂ π' hEE _ h')
  have hst : ∀ z ∈ N', ϖ z ∈ N' := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := (hmem z).1 hz
    exact (hmem _).2 ⟨π' • x, hNcA T₁ π' hπA x hx, map_letA_smul W T₁ F π' x⟩
  have hin : ∀ z ∈ NcS W T₂ c, (ϖ ^ a) z ∈ N' := by
    intro z hz
    rw [hϖ]
    obtain ⟨x, hx, e⟩ := hW1 c z hz
    exact (hmem _).2 ⟨x, hx, e⟩
  have hV : ∀ (i : ℕ), ∀ z ∈ NcS W T₂ c, ∃ y ∈ NcS W T₂ c,
      W.γD T₂ W.gam ((ϖ ^ i) z) - c₀ ^ i • (ϖ ^ i) z = (ϖ ^ (i + 1)) y := by
    intro i z hz
    obtain ⟨y, hy, e⟩ := w_grad W T₂ π' f c₀ hf htf (NcS W T₂ c) (hNcγ T₂) (hNcA T₂) (hNc1 T₂ hγ₂) i z hz
    exact ⟨y, hy, by rw [hϖ, hϖ]; exact e⟩
  have hN : ∀ (i : ℕ), ∀ z ∈ N', ∃ y ∈ N',
      W.γD T₂ W.gam ((ϖ ^ i) z) - c₀ ^ i • (ϖ ^ i) z = (ϖ ^ (i + 1)) y := by
    intro i z hz
    obtain ⟨y, hy, e⟩ := w_grad W T₂ π' f c₀ hf htf N' hXγ hXA hX1 i z hz
    exact ⟨y, hy, by rw [hϖ, hϖ]; exact e⟩
  exact (hmem _).1 (w_coker (W.γD T₂ W.gam) ϖ (NcS W T₂ c) N' a c₀ d hinj hst hin hV hN hd hd0 y hy)
end Formalism.MainNotions.N.Ln34
