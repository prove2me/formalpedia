-- Prove2me | solution 1 for GlobalTheory.TrivDescentCompare.exists_cubTriv_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:31:42.168466+00:00
-- url     : https://prove2.me/submissions/98ff1079-0bc6-43fb-8178-43856e1ea0aa

import Mathlib
import Definitions.hex_c1.hex_cc.Def_Development_AbelianVarietyTheory_Statements_LocalTrivialization_ConnectedSpaceTorus
import Definitions.hex_5b.hex_1e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_WeightBundle
import Definitions.hex_6d.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_NotExistsEvenTwistSymOne
import Definitions.hex_98.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SmoothProjOfFree
import Definitions.hex_e9.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsCPMapCompCancel
import Definitions.hex_09.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EvSurjective
import Definitions.hex_34.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_BiTrivTransport
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GeometricallyConnectedOfIsPullbackOfSurjective
import Definitions.hex_30.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ESecCompOfIsGrpPullback
import Definitions.hex_9f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUnitOfIsWtZero
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsValueEq
import Definitions.hex_23.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMemCommonChart
import Definitions.hex_35.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LiftConnectedOfTrivialUnique
import Theorems.hex_6a.hex_d2.Thm_GlobalTheory_TrivDescentCompare_cube_vals
import Theorems.hex_81.hex_3c.Thm_GlobalTheory_CubTransport_val_pmaps
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_93.hex_1b.Thm_GlobalTheory_coe_unitsAddMonoidAlgebraEquiv
import Theorems.hex_7b.hex_50.Thm_GlobalTheory_mem_coactionWeightSpace
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_7b.hex_27.Thm_GlobalTheory_trivialCoaction_apply
import Theorems.hex_bc.hex_c4.Thm_GlobalTheory_tupleCoface_last
import Theorems.hex_9d.hex_a0.Thm_GlobalTheory_tupleCoface_zero
import Theorems.hex_43.hex_26.Thm_GlobalTheory_tupleContraction_apply
import Theorems.hex_8d.hex_f4.Thm_P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_8d.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_up
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.coe_unitsAddMonoidAlgebraEquiv
attribute [local simp] GlobalTheory.mem_coactionWeightSpace
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.trivialCoaction_apply
attribute [local simp] GlobalTheory.tupleCoface_last
attribute [local simp] GlobalTheory.tupleCoface_zero
attribute [local simp] GlobalTheory.tupleContraction_apply
attribute [local simp] P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0



set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UU GlobalTheory.IndefiniteRowSideFullHecke.CubicalBundleRestrictions
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.TrivDescentCompare
open GlobalTheory.PairingLevels
variable {S : Scheme.{0}} {G H : Over S} [GrpObj G] [IsCommMonObj G] [GrpObj H] [IsCommMonObj H]
namespace GlobalTheory.TrivDescentCompare
theorem _root_.solution {i : H ⟶ G} [IsMonHom i] {P : CP G} {P₀ : CP H} {hw w}
    (hP : IsCPMap P₀ P (𝟙 S) i.left hw w) (σ₀ : CubTriv P₀.c (𝟙 H)) (e₀ : σ₀.Even) : ∃ σ : CubTriv P.c i, σ.Even := by
  have hc : ∀ k : Fin 2, ![(𝟙 H :).left, (1 : H ⟶ H).left] k ≫ i.left = 𝟙 _ ≫ ![i.left, (1 : H ⟶ G).left] k :=
    fun k => by
    fin_cases k
    · rfl
    · exact (congrArg (·.left) (MonObj.one_comp i)).trans (Category.id_comp _).symm
  have up : ∀ φ : Fin 2 → (H.left ⟶ G.left), (∀ k, ![(𝟙 H :).left, (1 : H ⟶ H).left] k ≫ i.left = 𝟙 _ ≫ φ k) →
      ∃ t : LB.Gen (LB.LinComb P.L.L φ ![1, -1]), t.IsGen ∧ PMaps w _ φ _ σ₀.s t (𝟙 _) := fun φ hφ => by
    obtain rfl : φ = fun k => ![(𝟙 H :).left, (1 : H ⟶ H).left] k ≫ i.left :=
      funext fun k => ((hφ k).trans (Category.id_comp _)).symm
    obtain ⟨t, ht, h⟩ := exists_up ((isGen_iff w).1 hP.gen) P.L.isLB P₀.L.isLB σ₀.s σ₀.gen
    refine ⟨t, ht, fun Z r z p q hp hq => ?_⟩
    rw [Category.comp_id]
    exact h Z r z p q (Set.mem_iInter.2 hp) (Set.mem_iInter.2 hq)
  obtain ⟨a, ha, Ha⟩ := up _ hc
  have v : ∀ (Z : Over S) (t : Z ⟶ H) (z : Z.left) (J) (J'), Good P.L.L z J → Good P₀.L.L z J' → val a t.left z J =
      isoV w z J J' t.left * (isoV w z J J' (1 : Z ⟶ H).left)⁻¹ * val σ₀.s t.left z J' := fun Z t z J J' hJ hJ' => by
    refine (congrArg (fun r => val a r z J) (Category.comp_id _).symm).trans
      ((CubTransport.val_pmaps hc Ha t.left hJ hJ').trans (congrArg (· * _) ?_))
    rw [Fin.prod_univ_two]
    show isoV w z J J' (t ≫ 𝟙 H).left ^ (1 : ℤ) * isoV w z J J' (t ≫ (1 : H ⟶ H)).left ^ (-1 : ℤ) = _
    rw [MonObj.comp_one, Category.comp_id, zpow_one, zpow_neg, zpow_one]
  refine ⟨⟨a, ha, fun T x y u z J hJ => ?_⟩, fun T x z J hJ => ?_⟩
  all_goals
    obtain ⟨J', hJ'⟩ := exists_good_pt P₀.L.isLB z
    obtain ⟨W, C, hW, hC, c₁, c⟩ := cube_vals hP hJ hJ'
    have v' := fun t => v T t z J J' hJ hJ'
    simp only [← hW] at v'
  · let ρ : Over.mk (T.hom ≫ 𝟙 S) ⟶ T := Over.homMk (𝟙 T.left) (by simp)
    have e : ∀ b : T ⟶ H, toBase hw b = ρ ≫ b ≫ i := fun b => Over.OverMorphism.ext (Category.id_comp _).symm
    have e' : (lift (toBase hw x) (lift (toBase hw y) (toBase hw u))).left =
        (lift (x ≫ i) (lift (y ≫ i) (u ≫ i))).left := by
      rw [e, e, e, ← comp_lift, ← comp_lift]; exact Category.id_comp _
    have k : C x y u = cubV P.c z J (x ≫ i) (y ≫ i) (u ≫ i) := (hC x y u).trans
      (congrArg (fun r => val (L := P.L.L) (φ := thφ G (x3 G)) (ε := thε) P.c.t r z J) e')
    have b := congrArg Additive.ofMul (σ₀.cub T x y u z J' hJ')
    have d := congrArg Additive.ofMul (c x y u)
    apply Additive.ofMul.injective
    simp only [v', k, ofMul_mul, ofMul_inv, Category.comp_id] at b d ⊢
    linear_combination (norm := abel) b - d
  · have b := congrArg Additive.ofMul (e₀ T x z J' hJ')
    have d := congrArg Additive.ofMul (c₁ x)
    show val a _ z J = val P.sym (x.left ≫ i.left) z J * val a _ z J
    apply Additive.ofMul.injective
    simp only [v', ofMul_mul, ofMul_inv, Category.comp_id] at b d ⊢
    linear_combination (norm := abel) b - d
end GlobalTheory.TrivDescentCompare
