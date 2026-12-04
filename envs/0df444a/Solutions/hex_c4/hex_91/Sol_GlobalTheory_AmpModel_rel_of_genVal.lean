-- Prove2me | solution 1 for GlobalTheory.AmpModel.rel_of_genVal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:07:11.085459+00:00
-- url     : https://prove2.me/submissions/db7b7e41-c3ee-48cd-981c-d317e3c86ceb

import Mathlib
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_0c.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LinearIndependentOfDetMemNonZeroDivisors
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_7e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CardZerosOnTorsionLeOfSymmetricVeryAmple
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_b2.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOfValFGeneric
import Theorems.hex_5f.hex_58.Thm_GlobalTheory_AmpModel_eq_of_valF_generic
import Theorems.hex_e1.hex_c3.Thm_GlobalTheory_AmpModel_exists_eq_spMap_pt
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_84.hex_68.Thm_GlobalTheory_Points_valF_eq_valR
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div
import Theorems.hex_5c.hex_75.Thm_GlobalTheory_isIntegral_left_of_isSemiAbelian
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.AmpModel
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
variable {S : ThetaSys o Ω} {ρ : S.Real} {M : RatModel o Ω} {U₀ : M.Z.Opens} {EE : M.Lat S.J} (Z : ZHOut ρ M U₀ EE)
namespace GlobalTheory.AmpModel
theorem _root_.solution (hU₀ : (U₀ : Set M.Z).Nonempty) (k : ℤ) {I : Type} [Fintype I]
    (t : I → LB.Sec (LPow ρ.P.A ρ.P.L k (baseOver (Sp S.R)))) {W W₁ W₂ : M.Z.Opens} (h₁ : W ≤ W₁) (h₂ : W ≤ W₂)
    {n : ℕ} {c : I → Ω} {d : Fin n → I → Ω} {σ} {τ : Fin n → _}
    (hσ : GenVal ρ M U₀ Z.u₀ Z.G Z.φ Z.L.L Z.w k t c (Z.G.hom ⁻¹ᵁ W₁) σ)
    (hτ : ∀ i, GenVal ρ M U₀ Z.u₀ Z.G Z.φ Z.L.L Z.w k t (d i) (Z.G.hom ⁻¹ᵁ W₂) (τ i))
    (m : Fin n → Γ(M.Z, W)) (hm : ∀ l, c l = ∑ i, valF M.pt W (m i) * d i l)
    (Y : Scheme.{0}) (r : Y ⟶ Z.G.left) (y : Y) (j) (hy : Z.G.hom (r y) ∈ W)
    (hj : r y ∈ (powAlong Z.L.L k (𝟙 _)).U j) :
    gs r y _ (σ j) = ∑ i, gs (r ≫ Z.G.hom) y W (m i) * gs r y _ (τ i j) := by
  obtain ⟨jL, rfl⟩ : ∃ jL, j = fun _ => jL := ⟨j 0, funext fun a => by rw [Subsingleton.elim a 0]⟩
  have := Z.semi
  have : IsIntegral Z.G.left := isIntegral_left_of_isSemiAbelian Z.G
  let K : Type := Z.G.left.residueField (genericPoint Z.G.left)
  let ξ : Sp K ⟶ Z.G.left := Z.G.left.fromSpecResidueField _
  have hξ : ∀ w, ξ w = genericPoint Z.G.left := fun w => Scheme.fromSpecResidueField_apply _ w
  have hξU : ∀ {U : Z.G.left.Opens} {x}, x ∈ U → ⊤ ≤ ξ ⁻¹ᵁ U := fun {U x} hx =>
    top_le_preimage_of_specializes (fun w => by rw [hξ]; exact genericPoint_specializes _) hx
  have hsurj : Function.Surjective Z.G.hom := fun z => ⟨eSec Z.G z, congrArg (fun q => q z) (Over.w η[Z.G])⟩
  have hgen : ∀ w, (ξ ≫ Z.G.hom) w = genericPoint M.Z := fun w => by
    have := (genericPoint_spec Z.G.left).image Z.G.hom.continuous
    rw [Set.image_univ, hsurj.range_eq, closure_univ, ← hξ w] at this
    exact this.eq (genericPoint_spec M.Z)
  obtain ⟨β, hβ⟩ := exists_eq_spMap_pt M _ hgen
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Sp K ⟶ U₀.toScheme, x₀ ≫ U₀.ι = ξ ≫ Z.G.hom :=
    ⟨IsOpenImmersion.lift U₀.ι _ (by
      rintro _ ⟨w, rfl⟩
      rw [Scheme.Opens.range_ι, hgen]
      exact (genericPoint_specializes _).mem_open U₀.isOpen hU₀.some_mem), IsOpenImmersion.lift_fac _ _ _⟩
  let g : Sp K ⟶ pullback ρ.P.A.hom Z.u₀ := Z.cart.1.lift ξ x₀ hx₀.symm
  have hg₁ : g ≫ Z.φ = ξ := Z.cart.1.lift_fst _ _ _
  have hg₂ : g ≫ pullback.snd _ _ = x₀ := Z.cart.1.lift_snd _ _ _
  let p : Sp K ⟶ (baseOver (Sp S.R) ⊗ ρ.P.A).left :=
    pullback.lift (g ≫ pullback.fst _ _ ≫ ρ.P.A.hom) (g ≫ pullback.fst _ _) (by simp)
  have hp : p ≫ (snd (baseOver (Sp S.R)) ρ.P.A).left = g ≫ pullback.fst _ _ := pullback.lift_snd _ _ _
  obtain ⟨jP, hjP⟩ := exists_chart ρ.P.isLB ((g ≫ pullback.fst ρ.P.A.hom Z.u₀) (IsLocalRing.closedPoint K))
  have a₁ : g ≫ pullback.snd _ _ ≫ U₀.ι = spMap β ≫ M.pt := by rw [← Category.assoc, hg₂, hx₀, hβ]
  have a₂ : ⊤ ≤ (g ≫ pullback.fst ρ.P.A.hom Z.u₀) ⁻¹ᵁ ρ.P.L.U jP := (Points.le_preimage_iff _ _).2 hjP
  have a₃ : ⊤ ≤ (g ≫ Z.φ) ⁻¹ᵁ Z.L.L.U jL := by rw [hg₁]; exact hξU (Set.mem_iInter.1 hj 0)
  have e₁ := hσ K β g p jP jL a₁ hp ((top_le_preimage_iff _ _).1 a₂) ((top_le_preimage_iff _ _).1 a₃)
    ((top_le_preimage_iff _ _).1 (by rw [hg₁]; exact hξU (x := r y) (h₁ hy)))
  have e₂ := fun i => hτ i K β g p jP jL a₁ hp ((top_le_preimage_iff _ _).1 a₂) ((top_le_preimage_iff _ _).1 a₃)
    ((top_le_preimage_iff _ _).1 (by rw [hg₁]; exact hξU (x := r y) (h₂ hy)))
  rw [hg₁] at e₁ e₂
  have hw : valF g _ (Z.w.s (fun _ => jP, fun _ => jL)).val ≠ 0 := by
    have hle : ⊤ ≤ g ⁻¹ᵁ (LB.div (ρ.P.L.pull (pullback.fst ρ.P.A.hom Z.u₀)) (Z.L.L.pull Z.φ)).U (fun _ => jP, fun _ => jL) :=
      fun w hw => ⟨mem_pull.2 (a₂ hw), mem_pull.2 (a₃ hw)⟩
    rw [Points.valF_eq_valR, Points.valR_eq g _ hle]
    exact ((Units.isUnit _).map _).ne_zero
  have e₃ : valF ξ _ (σ fun _ => jL) = ∑ i, β (valF M.pt W (m i)) * valF ξ _ (τ i fun _ => jL) := by
    refine mul_left_cancel₀ (zpow_ne_zero k hw) ?_
    rw [← e₁, Finset.mul_sum]
    refine Eq.trans ?_ (Finset.sum_congr rfl fun i _ => (congrArg (β (valF M.pt W (m i)) * ·) (e₂ i)).trans
      (mul_left_comm _ _ _))
    simp only [hm, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, _root_.mul_assoc]
    rw [Finset.sum_comm]
  let O : Z.G.left.Opens := Z.G.hom ⁻¹ᵁ W ⊓ (powAlong Z.L.L k (𝟙 _)).U fun _ => jL
  have hO : r y ∈ O := ⟨hy, hj⟩
  have l₁ : O ≤ Z.G.hom ⁻¹ᵁ W₁ ⊓ (powAlong Z.L.L k (𝟙 _)).U fun _ => jL := fun x hx => ⟨h₁ hx.1, hx.2⟩
  have l₂ : O ≤ Z.G.hom ⁻¹ᵁ W₂ ⊓ (powAlong Z.L.L k (𝟙 _)).U fun _ => jL := fun x hx => ⟨h₂ hx.1, hx.2⟩
  have e₄ : resG _ l₁ (σ fun _ => jL) =
      ∑ i, resG _ (inf_le_left : O ≤ _) ((Z.G.hom.app W).hom (m i)) * resG _ l₂ (τ i fun _ => jL) := by
    refine eq_of_valF_generic ξ hξ (hξU hO) (((Points.valR_res ξ l₁ (hξU hO) _).trans e₃).trans (Eq.symm ?_))
    rw [Points.valF_eq_valR, Points.valR_eq ξ O (hξU hO), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, ← Points.valR_eq, ← Points.valR_eq]
    refine congrArg₂ (· * ·) ((Points.valR_res ξ _ (hξU hO) _).trans ((Points.valR_comp ξ Z.G.hom W _).symm.trans ?_))
      (Points.valR_res ξ l₂ (hξU hO) _)
    rw [hβ]
    exact Points.valR_spMap_comp β M.pt W (M.top_le_preimage_pt ⟨_, hy⟩) _
  refine (gs_res r y l₁ hO _).symm.trans ((congrArg (gs r y O) e₄).trans ?_)
  rw [gs_eq r y O hO, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← gs_eq r y O hO, gs_mul r y O hO]
  exact congrArg₂ (· * ·) ((gs_res r y _ hO _).trans (gs_pull r Z.G.hom y W hy _)) (gs_res r y l₂ hO _)
end GlobalTheory.AmpModel
