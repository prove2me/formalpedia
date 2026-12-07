-- Prove2me | solution 2 for GlobalTheory.GaugeTransport.exists_fin_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:42:52.455043+00:00
-- url     : https://prove2.me/submissions/bf2934fc-ff32-4616-bf65-bfd1667f780f

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_11.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MuGPreimageConj
import Definitions.hex_4a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsClosedEmbeddingOfCongruenceSubgroupsConj
import Definitions.hex_79.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicUnitaryHaarBiInvariant
import Definitions.hex_2d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_f2.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaugeVolumeEqOfSemilinearIsometryGenus
import Theorems.hex_22.hex_2a.Thm_GlobalTheory_GaugeTransport_exists_unitary_equiv
import Theorems.hex_15.hex_e4.Thm_GlobalTheory_GaugeTransport_stab_and_cong
import Theorems.hex_47.hex_c9.Thm_GlobalTheory_GaugeTransport_exists_adele_equiv
import Theorems.hex_d1.hex_38.Thm_GlobalTheory_GaugeTransport_adele_hom_ext
import Theorems.hex_ea.hex_69.Thm_GlobalTheory_GaugeTransport_mem_of_mem_span
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_67.hex_d8.Thm_Formalism_UG_P_csScale_sigR_mem
import Theorems.hex_25.hex_5a.Thm_Formalism_UG_P_integral_adele_approximation_holds
import Theorems.hex_cc.hex_32.Thm_Formalism_UG_P_span_recovery_of_integral_adelic_approx
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_ee.hex_a4.Thm_GlobalTheory_PointEquivariance_lamX_eq
import Theorems.hex_83.hex_79.Thm_GlobalTheory_StabUnfold_isClosedEmbedding_of_conj_Kg
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open scoped TensorProduct NNReal
noncomputable section
open GlobalTheory GlobalTheory.GaugeTransport
open Formalism.UG
namespace GlobalTheory.GaugeTransport
theorem _root_.solution (I I' : AutInst) (e : I'.E ≃+* I.E) (A : Matrix (Fin I.n) (Fin I'.n) I.E)
    (A' : Matrix (Fin I'.n) (Fin I.n) I.E) (xf : I.Gf) (he : ∀ y, e (star y) = star (e y))
    (h1 : A * A' = 1) (h2 : A' * A = 1) (hA : Aᴴ * I.J * A = I'.J.map e)
    (hL : ∀ y : Fin I'.n → I'.E, y ∈ I'.L ↔ A *ᵥ (fun i => e (y i)) ∈ lamX I (1, xf)) :
    ∃ T : I'.Gf ≃ₜ* I.Gf, (∀ g, g ∈ I'.Kset ↔ xf⁻¹ * T g * xf ∈ I.Kset) ∧
      ∀ (g : I'.Gf) (γ : Matrix (Fin I'.n) (Fin I'.n) I'.E),
        I'.fmat g = γ.map (inclE (F := I'.F) (Af I'.F)) ↔
          I.fmat (T g) = (A * γ.map e * A').map (inclE (F := I.F) (Af I.F)) := by
  obtain ⟨ρ, r1, r2⟩ := exists_adele_equiv (F := I.F) (F' := I'.F) e
  set ι := inclE (F := I.F) (E := I.E) (Af I.F) with hι
  set ι' := inclE (F := I'.F) (E := I'.E) (Af I'.F) with hι'
  have s1 : ∀ x, sigR I.cm.sig (Af I.F) (ι x) = ι (star x) := fun x => rfl
  have s2 : ∀ x, sigR I'.cm.sig (Af I'.F) (ι' x) = ι' (star x) := fun x => rfl
  have r3 : ∀ y, ρ (sigR I'.cm.sig (Af I'.F) y) = sigR I.cm.sig (Af I.F) (ρ y) :=
    adele_hom_ext (ρ.toRingHom.comp (sigR I'.cm.sig (Af I'.F))) ((sigR I.cm.sig (Af I.F)).comp ρ.toRingHom)
      (fun y hy => (r2 _).1 (Formalism.UG.P.csScale_sigR_mem _ hy))
      (fun y hy => Formalism.UG.P.csScale_sigR_mem _ ((r2 _).1 hy))
      (fun x => by
        change ρ (sigR _ _ (ι' x)) = sigR _ _ (ρ (ι' x))
        rw [s2, r1, r1, s1, he])
  have k1 : A.map ι * A'.map ι = 1 := by rw [← Matrix.map_mul, h1, Matrix.map_one _ (map_zero _) (map_one _)]
  have k2 : A'.map ι * A.map ι = 1 := by rw [← Matrix.map_mul, h2, Matrix.map_one _ (map_zero _) (map_one _)]
  have k3 : ∀ γ : Matrix (Fin I'.n) (Fin I'.n) I'.E, (γ.map ι').map ρ = (γ.map e).map ι := fun γ => by
    ext i j; exact r1 _
  obtain ⟨T₀, hT₀⟩ := exists_unitary_equiv ρ _ _ r3 (I'.J.map ι') (I.J.map ι) (A.map ι) (A'.map ι) k1 k2 (by
    rw [k3, ← hA, Matrix.map_mul, Matrix.map_mul]
    rfl)
  let T₁ : I'.Gf ≃* I.Gf := T₀
  have hT₁ : ∀ g, I.fmat (T₁ g) = A.map ι * (I'.fmat g).map ρ * A'.map ι := hT₀
  have hLf : I.Lf = latS (F := I.F) (Af I.F) (IntAf I.F I.E) I.L := by
    unfold AutInst.Lf lamAf latS
    rw [Set.image_eq_range]
    rfl
  have hR : ∀ z : Fin I.n → I.E ⊗[I.F] Af I.F, I.fmat xf⁻¹ *ᵥ z ∈ I.Lf ↔
      z ∈ Submodule.span (IntAf I.F I.E)
        ((fun x i => ι (x i)) '' (lamX I (1, xf) : Set (Fin I.n → I.E))) := by
    intro z
    rw [GlobalTheory.PointEquivariance.lamX_eq, hLf]
    exact (Formalism.UG.P.span_recovery_of_integral_adelic_approx Formalism.UG.P.integral_adele_approximation_holds I.F I.E (Fin I.n) I.L
      (Module.Finite.iff_fg.2 I.L_fg) I.L_span _ z).symm
  let Ψ : (Fin I'.n → I'.E ⊗[I'.F] Af I'.F) →+ (Fin I.n → I.E ⊗[I.F] Af I.F) :=
    { toFun := fun w => A.map ι *ᵥ fun i => ρ (w i)
      map_zero' := by
        have : (fun i => ρ ((0 : Fin I'.n → _) i)) = 0 := by funext i; simp
        rw [this, Matrix.mulVec_zero]
      map_add' := fun a b => by
        rw [← Matrix.mulVec_add]
        congr 1
        funext i; simp }
  let Ψ' : (Fin I.n → I.E ⊗[I.F] Af I.F) →+ (Fin I'.n → I'.E ⊗[I'.F] Af I'.F) :=
    { toFun := fun z i => ρ.symm ((A'.map ι *ᵥ z) i)
      map_zero' := by funext i; simp
      map_add' := fun a b => by funext i; simp [Matrix.mulVec_add] }
  have p1 : ∀ w, Ψ' (Ψ w) = w := fun w => by
    funext i
    change ρ.symm ((A'.map ι *ᵥ (A.map ι *ᵥ fun i => ρ (w i))) i) = w i
    rw [Matrix.mulVec_mulVec, k2, Matrix.one_mulVec, ρ.symm_apply_apply]
  have p2 : ∀ z, Ψ (Ψ' z) = z := fun z => by
    change (A.map ι *ᵥ fun i => ρ (ρ.symm ((A'.map ι *ᵥ z) i))) = z
    simp only [ρ.apply_symm_apply]
    rw [Matrix.mulVec_mulVec, k1, Matrix.one_mulVec]
  have p3 : ∀ y : Fin I'.n → I'.E, Ψ (fun i => ι' (y i)) = fun i => ι ((A *ᵥ fun i => e (y i)) i) := by
    intro y
    funext i
    rw [RingHom.map_mulVec]
    change (A.map ι *ᵥ fun i => ρ (ι' (y i))) i = _
    simp only [r1]
    rfl
  have p4 : ∀ r w, Ψ (r • w) = ρ r • Ψ w := fun r w => by
    change (A.map ι *ᵥ fun i => ρ (r * w i)) = ρ r • (A.map ι *ᵥ fun i => ρ (w i))
    rw [← Matrix.mulVec_smul]
    congr 1
    funext i; simp
  have p5 : ∀ r z, Ψ' (r • z) = ρ.symm r • Ψ' z := fun r z => by
    rw [← p1 (ρ.symm r • Ψ' z), p4, p2, ρ.apply_symm_apply]
  have hX : I.fmat xf * I.fmat xf⁻¹ = 1 := Units.mul_inv _
  have hXi : I.fmat xf⁻¹ * I.fmat xf = 1 := Units.inv_mul _
  let Φ := (Matrix.mulVecLin (I.fmat xf⁻¹)).toAddMonoidHom.comp Ψ
  have hΦ : ∀ w, Φ w = I.fmat xf⁻¹ *ᵥ Ψ w := fun w => rfl
  have hb : Function.Bijective Φ := by
    refine Function.bijective_iff_has_inverse.2 ⟨fun z => Ψ' (I.fmat xf *ᵥ z), fun w => ?_, fun z => ?_⟩
    · simp only [hΦ]
      rw [Matrix.mulVec_mulVec, hX, Matrix.one_mulVec, p1]
    · simp only [hΦ]
      rw [p2, Matrix.mulVec_mulVec, hXi, Matrix.one_mulVec]
  have hmem : ∀ w, w ∈ I'.Lf ↔ Φ w ∈ I.Lf := by
    intro w
    rw [hΦ, hR]
    constructor
    · refine mem_of_mem_span _ _ Ψ ρ (fun s hs => (r2 s).1 hs) p4 ?_ w
      rintro _ ⟨y, rfl⟩
      exact Submodule.subset_span ⟨_, (hL y).1 y.2, (p3 y).symm⟩
    · intro h
      rw [← p1 w]
      refine mem_of_mem_span _ _ Ψ' ρ.symm (fun s hs => (r2 _).2 (by rwa [ρ.apply_symm_apply])) p5 ?_ _ h
      rintro _ ⟨y, hy, rfl⟩
      have e1 : (A *ᵥ fun i => e (e.symm ((A' *ᵥ y) i))) = y := by
        simp only [e.apply_symm_apply]
        rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
      have e2 := p3 fun i => e.symm ((A' *ᵥ y) i)
      rw [e1] at e2
      beta_reduce
      rw [← e2, p1]
      exact Submodule.subset_span ⟨⟨_, (hL _).2 (by rwa [e1])⟩, rfl⟩
  have key := fun g : I'.Gf => stab_and_cong I.Lf I'.Lf Φ hb hmem (I'.fmat g)
    (I.fmat xf⁻¹ * I.fmat (T₁ g) * I.fmat xf) (fun w => by
      rw [hΦ, hΦ, Matrix.mulVec_mulVec, Matrix.mul_assoc, hX, Matrix.mul_one, ← Matrix.mulVec_mulVec, hT₁]
      congr 1
      change _ *ᵥ (A.map ι *ᵥ fun i => ρ (w i)) = A.map ι *ᵥ fun i => ρ ((I'.fmat g *ᵥ w) i)
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, k2, Matrix.mul_one, ← Matrix.mulVec_mulVec]
      congr 1
      funext i
      exact (RingHom.map_mulVec ρ.toRingHom _ _ i).symm)
  have hK : ∀ g, g ∈ I'.Kset ↔ xf⁻¹ * T₁ g * xf ∈ I.Kset := fun g => (key g).1
  have hE := GlobalTheory.StabUnfold.isClosedEmbedding_of_conj_Kg I I' T₁.toMonoidHom xf
    fun N g => and_congr (hK g) ((key g).2 N)
  have c2 : Continuous T₁.symm := hE.isInducing.continuous_iff.2 (by
    have : (T₁.toMonoidHom : I'.Gf → I.Gf) ∘ T₁.symm = id := funext T₁.apply_symm_apply
    rw [this]
    exact continuous_id)
  refine ⟨{ T₁ with continuous_toFun := hE.continuous, continuous_invFun := c2 }, hK, fun g γ => ?_⟩
  change _ ↔ I.fmat (T₁ g) = _
  rw [hT₁, Matrix.map_mul, Matrix.map_mul, ← k3]
  exact (conjMat ρ (A.map ι) (A'.map ι) k1 k2).injective.eq_iff.symm
end GlobalTheory.GaugeTransport
