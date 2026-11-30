-- Prove2me | solution 1 for GlobalTheory.LN.Model.exists_ampFrames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:23:09.908818+00:00
-- url     : https://prove2.me/submissions/62838728-2449-4941-ba55-7bc963f07760

import Mathlib
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_cc.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoAppTopOfIsPullbackOfSurjective
import Definitions.hex_a7.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsStandardSmoothOfRelativeDimensionAwayJacobian
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_05.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArcBaseExamples
import Theorems.hex_9d.hex_28.Thm_GlobalTheory_LN_Model_mem_chart
import Theorems.hex_a7.hex_65.Thm_GlobalTheory_LN_Model_exists_chartFrame
import Theorems.hex_ac.hex_df.Thm_GlobalTheory_LN_Model_lin_of
import Theorems.hex_73.hex_9d.Thm_GlobalTheory_LN_Model_basisAlong_of
import Theorems.hex_42.hex_45.Thm_GlobalTheory_LN_Model_gs_unit_overlap
import Theorems.hex_b9.hex_06.Thm_GlobalTheory_LN_Frames_basisAlong_of
import Theorems.hex_d9.hex_99.Thm_GlobalTheory_LN_Frames_exists_chartFrame
import Theorems.hex_65.hex_c7.Thm_GlobalTheory_LN_Frames_gs_unit_overlap
import Theorems.hex_43.hex_70.Thm_GlobalTheory_LN_Frames_lin_of
import Theorems.hex_2c.hex_92.Thm_GlobalTheory_LN_Frames_mem_chart
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_f9.hex_34.Thm_GlobalTheory_ProperFunctions_isIso_appTop_of_isAffine
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_e0.hex_4f.Thm_GlobalTheory_exists_sec_oneTerm
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9c.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_cocycle
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.LN GlobalTheory.LN.Model
variable {Z : Scheme.{0}} (G : Over Z) (A : LB Z) (N : ℕ)
namespace GlobalTheory.LN.Model
theorem _root_.solution [IsProper G.hom] [Flat G.hom] [GeometricallyIntegral G.hom] (hA : IsAmpleLB A) :
    ∃ F : AmpFrames G (A.pull G.hom) N, F.A = A ∧ F.n = 1 ∧ F.r = -1 - N ∧ F.s = 1 := by
  have hT : ∀ (i : A.ι) (t : (Over.mk (A.U i).ι).left), (Over.mk (A.U i).ι).hom t ∈ A.U i := fun i t => t.2
  choose th hth using fun i => exists_chartFrame G A 1 hA.isLB _ i (hT i)
  choose b hb using fun i => exists_chartFrame G A N hA.isLB _ i (hT i)
  refine ⟨⟨A, hA.isLB, fun z => ?_, 1, th, fun i _ => b i, -1 - N, 1, fun i j => ?_, fun i V _ _ _ hV χ _ => ?_⟩,
    rfl, rfl, rfl, rfl⟩
  · obtain ⟨n, hn, s, hs⟩ := hA.exists_affine z
    obtain ⟨s', e, -⟩ := exists_sec_oneTerm A (K' := Fin 1) (e' := (n : ℤ)) rfl s
    exact ⟨n, s', hn, by rw [← e] at hs; exact hs⟩
  · have hi : ∀ t : (Over.mk (A.U i ⊓ A.U j).ι).left, (Over.mk (A.U i ⊓ A.U j).ι).hom t ∈ A.U i := fun t => t.2.1
    have hj : ∀ t : (Over.mk (A.U i ⊓ A.U j).ι).left, (Over.mk (A.U i ⊓ A.U j).ι).hom t ∈ A.U j := fun t => t.2.2
    let u : Γ((A.U i ⊓ A.U j).toScheme, ⊤)ˣ := Units.map (A.U i ⊓ A.U j).topIso.inv.hom.toMonoidHom (A.g i j)⁻¹
    have hu : ∀ (k : ℕ) y, gs (fst (Over.mk (A.U i ⊓ A.U j).ι) G).left y ⊤ (u ^ k).val =
        (gm (𝟙 _ ≫ (snd (Over.mk (A.U i ⊓ A.U j).ι) G).left ≫ G.hom) y _ (A.g j i) ^ k).val := fun k y => by
      have e : (u ^ k).val = (A.U i ⊓ A.U j).topIso.inv.hom ((A.g i j)⁻¹ ^ k).val := by
        simp only [u, ← map_pow]; rfl
      have m₁ := mem_chart G A hi (𝟙 _) y
      have m₂ := mem_chart G A hj (𝟙 _) y
      rw [e, gs_unit_overlap, map_pow, map_inv]
      congr 2
      exact (eq_inv_of_mul_eq_one_right ((gm_cocycle hA.isLB _ y m₁ m₂ m₁).trans (gm_self hA.isLB _ y m₁))).symm
    have h1 : ∀ (k : ℕ) y, gs (fst (Over.mk (A.U i ⊓ A.U j).ι) G).left y ⊤ 1 =
        (gm (𝟙 _ ≫ (snd (Over.mk (A.U i ⊓ A.U j).ι) G).left ≫ G.hom) y _ (A.g i i) ^ k).val := fun k y => by
      rw [gm_self hA.isLB _ y (mem_chart G A hi (𝟙 _) y), one_pow, gs_eq _ y ⊤ trivial, map_one, map_one]; rfl
    obtain ⟨t, ht⟩ := exists_chartFrame G A 1 hA.isLB _ i hi
    obtain ⟨t', ht'⟩ := exists_chartFrame G A N hA.isLB _ i hi
    refine ⟨u, Matrix.GeneralLinearGroup.scalar (Fin 1) (u ^ N),
      ⟨t, lin_of G A 1 hA.isLB _ hi hi (hth i) ht _ rfl _ (h1 1),
        lin_of G A 1 hA.isLB _ hi hj (hth j) ht _ rfl _ (fun y => by simpa only [pow_one] using hu 1 y)⟩,
      fun k => ⟨t', lin_of G A N hA.isLB _ hi hi (hb i) ht' _ rfl _ (h1 N),
        lin_of G A N hA.isLB _ hi hj (hb j) ht' _ rfl _ (fun y => ?_)⟩, ?_⟩
    · obtain rfl : k = 0 := Subsingleton.elim _ _
      exact hu N y
    · rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, pow_one, zpow_one, ← zpow_natCast, ← zpow_add,
        sub_add_cancel, zpow_neg_one]
      simp only [u, map_inv, inv_inv]; rfl
  · have hi : ∀ t : (Over.mk (χ ≫ (A.U i).ι)).left, (Over.mk (χ ≫ (A.U i).ι)).hom t ∈ A.U i := fun t => (χ t).2
    have := hV.1
    have hbij : Function.Bijective (fst (Over.mk (χ ≫ (A.U i).ι)) G).left.appTop.hom := by
      have H : IsPullback (snd (Over.mk (χ ≫ (A.U i).ι)) G).left (fst (Over.mk (χ ≫ (A.U i).ι)) G).left G.hom
          (χ ≫ (A.U i).ι) := (IsPullback.of_hasPullback (χ ≫ (A.U i).ι) G.hom).flip
      have : IsProper (fst (Over.mk (χ ≫ (A.U i).ι)) G).left := MorphismProperty.of_isPullback H ‹_›
      have : Flat (fst (Over.mk (χ ≫ (A.U i).ι)) G).left := MorphismProperty.of_isPullback H ‹_›
      have : GeometricallyIntegral (fst (Over.mk (χ ≫ (A.U i).ι)) G).left := MorphismProperty.of_isPullback H ‹_›
      have : IsAffine (Over.mk (χ ≫ (A.U i).ι)).left := inferInstanceAs (IsAffine (Sp V))
      have : IsLocallyNoetherian (Over.mk (χ ≫ (A.U i).ι)).left := inferInstanceAs (IsLocallyNoetherian (Sp V))
      have := ProperFunctions.isIso_appTop_of_isAffine (fst (Over.mk (χ ≫ (A.U i).ι)) G).left
      exact ConcreteCategory.bijective_of_isIso _
    exact ⟨basisAlong_of G A 1 hA.isLB _ hi hbij (hth i), basisAlong_of G A N hA.isLB _ hi hbij (hb i)⟩
end GlobalTheory.LN.Model
