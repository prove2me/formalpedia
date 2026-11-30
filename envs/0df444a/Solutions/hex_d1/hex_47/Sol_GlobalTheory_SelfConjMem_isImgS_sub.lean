-- Prove2me | solution 1 for GlobalTheory.SelfConjMem.isImgS_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:19:29.260148+00:00
-- url     : https://prove2.me/submissions/17a20ed3-59ce-4cce-a912-7dd9a2406c07

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_96.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GapParts
import Definitions.hex_1e.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ProdDetMemHaO
import Definitions.hex_22.hex_57.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BlockProdMemAtSelfConjPlaces
import Theorems.hex_24.hex_b8.Thm_GlobalTheory_SelfConjMem_co_ne
import Theorems.hex_0e.hex_8d.Thm_GlobalTheory_SelfConjMem_sum_co
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_6c.hex_37.Thm_Formalism_BaseCaseIdentities_OrdGE_sub
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_65.hex_f0.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sub
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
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
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt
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
set_option autoImplicit false
noncomputable section
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.SelfConjMem
variable {C : Type} [Field C] {Ty : Type} {r : Ty → ℕ} {Orb : Type} [Fintype Orb] (tau : Orb → ZMod 2 → Ty)
  {N n : ℕ} (pl : Fin N × Fin 2 ↪ Fin n)
namespace GlobalTheory.SelfConjMem
theorem _root_.solution (hinj : Function.Injective fun x : Orb × ZMod 2 => tau x.1 x.2)
    (gm gi : Orb → ZMod 2 → Matrix (Fin 2) (Fin 2) C) (hg : ∀ o s, gi o s * gm o s = 1) {dd : ℕ}
    (X : ∀ o, RawChart C 2 (fun _ => Σ s : ZMod 2, Fin (r (tau o s))) (Fin 2 × Fin dd))
    (uv : (Σ τ : Ty, Fin (r τ)) → Fin dd → C)
    (hu : ∀ o g c x, (X o).u g c x = gm o c.1 x.1 g * uv ⟨tau o c.1, c.2⟩ x.2)
    (Q : MvPolynomial (Fin N × Var r tau) C) :
    IsImgS X pl (fun ℓ : Letter Ty r n => ℓ.2.2) (fun ℓ => uv ⟨ℓ.1, ℓ.2.1⟩) (MvPolynomial.aeval (sub tau pl gm) Q) Q := by
  refine ⟨co tau pl gi, fun ℓ hℓ => ?_, ?_⟩
  · have h1 := MvPolynomial.vars_bind₁ (sub tau pl gm) Q hℓ
    obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.1 h1
    obtain ⟨col, -, hc⟩ := Finset.mem_biUnion.1 (MvPolynomial.vars_sum_subset _ _ hx)
    have h2 : ℓ = lt tau pl x.1 x.2 col := by
      have := MvPolynomial.vars_mul _ _ hc
      simpa [MvPolynomial.vars_C, MvPolynomial.vars_X] using this
    subst h2
    refine ⟨x.1, col, rfl, fun ρ' w h => co_ne tau pl hinj gi _ _ _ h, ?_⟩
    rw [sum_co tau pl hinj gi (fun w => (X w.1).u w.2.1 w.2.2)]
    funext z
    have h3 : ∑ g, gm x.2.1 x.2.2.2.1 z.1 g * gi x.2.1 x.2.2.2.1 g col = if z.1 = col then 1 else 0 := by
      have h0 : gm x.2.1 x.2.2.2.1 * gi x.2.1 x.2.2.2.1 = 1 := mul_eq_one_comm.1 (hg x.2.1 x.2.2.2.1)
      have := congrFun (congrFun h0 z.1) col
      rwa [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [Finset.sum_apply, Pi.smul_apply, hu, smul_eq_mul]
    have h4 : ∀ g, gi x.2.1 x.2.2.2.1 g col * (gm x.2.1 x.2.2.2.1 z.1 g * uv ⟨tau x.2.1 x.2.2.2.1, x.2.2.2.2⟩ z.2) =
        (gm x.2.1 x.2.2.2.1 z.1 g * gi x.2.1 x.2.2.2.1 g col) * uv ⟨tau x.2.1 x.2.2.2.1, x.2.2.2.2⟩ z.2 := fun g => by ring
    simp only [h4, ← Finset.sum_mul, h3]
    split_ifs
    · rw [one_mul]; rfl
    · rw [zero_mul]
  · have key : (MvPolynomial.aeval (fun ℓ => ∑ x, MvPolynomial.C (co tau pl gi ℓ x) * MvPolynomial.X x)).comp
        (MvPolynomial.aeval (sub tau pl gm)) = AlgHom.id C (MvPolynomial (Fin N × Var r tau) C) := by
      refine MvPolynomial.algHom_ext fun x => ?_
      have h1 : ∀ col, (∑ x', MvPolynomial.C (co tau pl gi (lt tau pl x.1 x.2 col) x') * MvPolynomial.X x' :
          MvPolynomial (Fin N × Var r tau) C) =
          ∑ g, gi x.2.1 x.2.2.2.1 g col • MvPolynomial.X (x.1, ⟨x.2.1, g, x.2.2.2⟩) := by
        intro col
        rw [Fintype.sum_prod_type, Finset.sum_eq_single x.1]
        · rw [← sum_co tau pl hinj gi (fun w => (MvPolynomial.X (x.1, w) : MvPolynomial (Fin N × Var r tau) C))]
          exact Finset.sum_congr rfl fun w _ => (MvPolynomial.smul_eq_C_mul _ _).symm
        · intro ρ _ h
          exact Finset.sum_eq_zero fun w _ => by rw [co_ne tau pl hinj gi _ _ _ h, map_zero, zero_mul]
        · simp
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, sub, map_sum, map_mul, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, h1, AlgHom.id_apply]
      simp only [← MvPolynomial.smul_eq_C_mul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have h3 : ∀ g, ∑ col, gm x.2.1 x.2.2.2.1 col x.2.2.1 * gi x.2.1 x.2.2.2.1 g col = if g = x.2.2.1 then 1 else 0 := by
        intro g
        have := congrFun (congrFun (hg x.2.1 x.2.2.2.1) g) x.2.2.1
        rw [Matrix.mul_apply, Matrix.one_apply] at this
        rw [← this]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      simp only [← Finset.sum_smul, h3, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact (congrArg (fun φ => φ Q) key).symm
end GlobalTheory.SelfConjMem
