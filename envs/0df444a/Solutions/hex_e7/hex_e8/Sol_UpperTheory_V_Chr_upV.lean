-- Prove2me | solution 1 for UpperTheory.V.Chr.upV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:23:40.604801+00:00
-- url     : https://prove2.me/submissions/56703722-59d3-4f1c-a0be-2e315401ac79

import Definitions.hex_45.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ShaFamMono
import Definitions.hex_2a.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PartsSign
import Definitions.hex_79.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_LenLeAdd
import Definitions.hex_92.hex_77.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_KerResAb
import Definitions.hex_40.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_SelTwist
import Definitions.hex_27.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_QoBase
import Definitions.hex_80.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_ShaLenEq
import Definitions.hex_95.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalQuot
import Definitions.hex_ba.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalEmbTop
import Definitions.hex_41.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_ContTw
import Definitions.hex_4b.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_QoFacts
import Definitions.hex_93.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_LiftGens
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
import Theorems.hex_ac.hex_bf.Thm_KStar_Schema_IsCost_map
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_8b.hex_bf.Thm_ReciprocityTheory_AnForm_R_IntegerToRational_comap_map_eq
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
import Theorems.hex_29.hex_ed.Thm_UpperTheory_V_Base_contTw
import Theorems.hex_74.hex_3a.Thm_UpperTheory_V_Base_galEmbTop
import Theorems.hex_ba.hex_c9.Thm_UpperTheory_V_Base_galQuot
import Theorems.hex_4b.hex_69.Thm_UpperTheory_V_Base_kerResAb
import Theorems.hex_c4.hex_10.Thm_UpperTheory_V_Base_qoBase
import Theorems.hex_1e.hex_61.Thm_UpperTheory_V_Base_qoFacts
import Theorems.hex_13.hex_b3.Thm_UpperTheory_V_Base_selTwist
import Theorems.hex_d7.hex_39.Thm_UpperTheory_V_Base_selUp
import Theorems.hex_0a.hex_65.Thm_UpperTheory_V_Base_shaLenEq
import Theorems.hex_52.hex_89.Thm_UpperTheory_V_Chr_tw_apply
import Theorems.hex_3b.hex_e8.Thm_UpperTheory_V_LDataCardLeFinrank_contTw
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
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
attribute [local simp] GlobalTheory.CycInertial.coe_gen
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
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


section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Chr
private theorem lift_gens {Γ Q : Type} [Group Γ] [Group Q] (p : Γ →* Q) (hp : Function.Surjective p)
    (T : Finset Q) (hT : Subgroup.closure (T : Set Q) = ⊤) :
    ∃ T' : Finset Γ, T'.card ≤ T.card ∧ ⊤ ≤ Subgroup.closure (T' : Set Γ) ⊔ p.ker := by
  classical
  choose s hs using hp
  refine ⟨T.image s, Finset.card_image_le, ?_⟩
  rw [← Subgroup.comap_map_eq, MonoidHom.map_closure, Finset.coe_image, Set.image_image]
  simp only [hs, Set.image_id', hT, Subgroup.comap_top, le_refl]
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Chr
namespace UpperTheory.V.Chr
theorem _root_.solution :
    ∀ (k Ω : Type) [Field k] [NumberField k] [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω] (L : Type) [Field L] [NumberField L] [Algebra k L] [Algebra L Ω] [IsScalarTower k L Ω] [IsAlgClosure L Ω] [IsAbelianGalois k L]
          (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] (D : LData L Ω l) (e : ℕ) (ψ : G k Ω →* Oˣ), galOf k L Ω ≤ ψ.ker →
          ∀ T : Finset (L ≃ₐ[k] L), Subgroup.closure (T : Set (L ≃ₐ[k] L)) = ⊤ →
          V l e ψ ≤ shaLen D (e : ℤ) * eO l O + (T.card : ℕ∞) * h0 l e ψ ⊤ := by
  intro k Ω _ _ _ _ _ L _ _ _ _ _ _ _ l _ O _ _ _ _ _ D e ψ hψ T hT
  obtain ⟨hp, hker, -⟩ := galQuot k L Ω
  obtain ⟨T', hc, hT'⟩ := lift_gens _ hp T hT
  have hab : ∀ a ∈ (⊤ : Subgroup (G k Ω)), ∀ b ∈ (⊤ : Subgroup (G k Ω)), a * b * a⁻¹ * b⁻¹ ∈ galOf k L Ω := by
    intro a _ b _
    rw [← hker, MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv,
      mul_comm' (AlgEquiv.restrictNormalHom L a)]
    simp
  rw [hker] at hT'
  have hopen : IsOpen ((ψ⁻¹ : G k Ω →* Oˣ).ker : Set (G k Ω)) :=
    Subgroup.isOpen_mono (H₁ := galOf k L Ω) (fun g hg => by
      rw [MonoidHom.mem_ker, MonoidHom.inv_apply, MonoidHom.mem_ker.1 (hψ hg), inv_one]) (galEmbTop k L Ω).2.1
  have hk := kerResAb O (G k Ω) (QO l O) (rho l e ψ) ((contTw k Ω l).2.2 O _ _ hopen) (qoFacts l O).1
    (fun g => ⟨_, fun m => scalRep_apply _ _ g m⟩) (galOf k L Ω) ⊤ le_top hab T' (fun _ _ => trivial)
    (hT'.trans (Subgroup.le_topologicalClosure _))
  obtain ⟨⟨Φ, -⟩, -⟩ := selTwist O (G k Ω) (QO l O) _ (rho l e ψ) ψ (tw_apply l e ψ) (galOf k L Ω)
    (fun u hu => hψ hu) _ (conjStable_shaFam k Ω l)
  have hχ : chiO k Ω l O ^ (-(e : ℤ)) =
      (Units.map (algebraMap ℤ_[l] O).toMonoidHom).comp (cycZ k Ω l ^ (-(e : ℤ))) :=
    MonoidHom.ext fun g => (map_zpow (Units.map (algebraMap ℤ_[l] O).toMonoidHom) (cycZ k Ω l g) _).symm
  have hb := (qoBase l (G k Ω) O (cycZ k Ω l ^ (-(e : ℤ))) (galOf k L Ω) (shaFam k Ω l)).1
  rw [← hχ, Φ.length_eq] at hb
  have hs : shaLen D (e : ℤ) = _ := (shaLenEq k L Ω l D e).1
  refine (selUp O (G k Ω) (QO l O) (rho l e ψ) (galOf k L Ω) ⊤ le_top _ (conjStable_shaFam k Ω l)).1.trans
    (add_le_add (le_of_eq ?_) (hk.trans ?_))
  · rw [hs]
    exact hb
  · unfold h0
    gcongr
end UpperTheory.V.Chr
