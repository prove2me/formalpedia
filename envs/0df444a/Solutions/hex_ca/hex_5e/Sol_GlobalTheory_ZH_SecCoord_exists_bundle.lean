-- Prove2me | solution 1 for GlobalTheory.ZH.SecCoord.exists_bundle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:55:25.571376+00:00
-- url     : https://prove2.me/submissions/1f790083-a1b6-4f6f-804e-262f3b3700f9

import Mathlib
import Definitions.hex_a8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LocTheta
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_59.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsInvertibleMatrixChangeOfSpanEqStatement
import Definitions.hex_81.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLineBundleSectionsOfUnimodularTuplesStatement
import Definitions.hex_cd.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsAffineOpenOfLocalSectionCombinationLocusStatement
import Definitions.hex_e4.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaModelCoordinatesLocalBasis
import Theorems.hex_83.hex_16.Thm_GlobalTheory_ZH_SecCoord_exists_pt
import Theorems.hex_2e.hex_af.Thm_GlobalTheory_ZH_SecCoord_exists_lift
import Theorems.hex_47.hex_89.Thm_GlobalTheory_ZH_SecCoord_crd_chart
import Theorems.hex_22.hex_66.Thm_GlobalTheory_ZH_SecCoord_crd_ne_zero
import Theorems.hex_45.hex_f7.Thm_GlobalTheory_ZH_SecCoord_eq_of_valR_generic
import Theorems.hex_4d.hex_bd.Thm_GlobalTheory_ZH_SecCoord_isUnit_map_valR
import Theorems.hex_27.hex_54.Thm_GlobalTheory_ZH_SecCoord_exists_hom_generic
import Theorems.hex_d3.hex_75.Thm_GlobalTheory_ZH_SecCoord_exists_unit_generic
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_da.hex_76.Thm_GlobalTheory_T_exists_lineBundle_sections_of_unimodular_tuples
import Theorems.hex_a7.hex_d8.Thm_GlobalTheory_ZH_CrdCalc_crd_exists
import Theorems.hex_99.hex_a2.Thm_GlobalTheory_ZH_CrdCalc_valR_eq
import Theorems.hex_54.hex_13.Thm_GlobalTheory_ZH_CrdCalc_valR_mul
import Theorems.hex_97.hex_fb.Thm_GlobalTheory_ZH_CrdCalc_valR_res
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.SecCoord
open GlobalTheory.Points Matrix
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {M : RatModel o Ω}
  {U₀ : M.Z.Opens} {EE : M.Lat S.J}
namespace GlobalTheory.ZH.SecCoord
theorem _root_.solution (Q : Clos ρ M U₀ EE) (hs : Function.Surjective Q.P.hom) (W : M.Z.Opens)
    (b : Matrix S.J S.J Ω) (m : ∀ l, Matrix S.J S.J Γ(M.Z, W ⊓ Q.W l)) (hu : ∀ l, ∃ m', m l * m' = 1)
    (hm : ∀ l, ((W ⊓ Q.W l : M.Z.Opens) : Set M.Z).Nonempty →
      (m l).map (valF M.pt (W ⊓ Q.W l)) = b * (Q.c l).map (valF M.pt (Q.W l))) :
    ∃ (L : LB Q.P.left) (T : S.J → L.Sec), (∀ i, nonzeroLocus (T i) ≤ Q.P.hom ⁻¹ᵁ W) ∧
      ∀ l (K : Type) [Field K] (y : Sp K ⟶ (Q.P.hom ⁻¹ᵁ Q.W l).toScheme) (w : S.J → K),
        ⊤ ≤ (y ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι ≫ Q.P.hom) ⁻¹ᵁ W → Crd (Q.O1.pull (Q.P.hom ⁻¹ᵁ Q.W l).ι) (Q.σ l) y w →
        Crd L T (y ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι)
          ((m l).map (valR (y ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι ≫ Q.P.hom) (W ⊓ Q.W l)) *ᵥ w) := by
  let jj : ∀ l, (Q.P.hom ⁻¹ᵁ Q.W l).toScheme ⟶ Q.P.left := fun l => (Q.P.hom ⁻¹ᵁ Q.W l).ι
  let H : ∀ l, LB (Q.P.hom ⁻¹ᵁ Q.W l).toScheme := fun l => Q.O1.pull (jj l)
  let A : Type := Σ l, (H l).ι
  let V : A → Q.P.left.Opens := fun a => jj a.1 ''ᵁ (H a.1).U a.2 ⊓ Q.P.hom ⁻¹ᵁ W
  have le0 : ∀ a : A, jj a.1 ''ᵁ (H a.1).U a.2 ≤ Q.P.hom ⁻¹ᵁ Q.W a.1 := by
    rintro a _ ⟨x, -, rfl⟩
    exact x.2
  have le1 : ∀ a : A, V a ≤ Q.P.hom ⁻¹ᵁ (W ⊓ Q.W a.1) := fun a x hx => ⟨hx.2, le0 a hx.1⟩
  let t : ∀ a : A, S.J → Γ(Q.P.left, V a) := fun a i =>
    ∑ k, (Q.P.hom.appLE (W ⊓ Q.W a.1) (V a) (le1 a)).hom (m a.1 i k) *
      resG Q.P.left inf_le_left (((jj a.1).appIso ((H a.1).U a.2)).inv.hom ((Q.σ a.1 k).f a.2))
  have hin : ∀ (a : A) (K : Type) [Field K] (y : Sp K ⟶ (Q.P.hom ⁻¹ᵁ Q.W a.1).toScheme),
      ⊤ ≤ (y ≫ jj a.1) ⁻¹ᵁ V a → ⊤ ≤ y ⁻¹ᵁ (H a.1).U a.2 := fun a K _ y h =>
    le_preimage_mono y ((jj a.1).preimage_image_eq _).le (le_preimage_mono (y ≫ jj a.1) inf_le_left h)
  have hval : ∀ (a : A) (K : Type) [Field K] (y : Sp K ⟶ (Q.P.hom ⁻¹ᵁ Q.W a.1).toScheme),
      ⊤ ≤ (y ≫ jj a.1) ⁻¹ᵁ V a → (fun i => valR (y ≫ jj a.1) (V a) (t a i)) =
        (m a.1).map (valR (y ≫ jj a.1 ≫ Q.P.hom) (W ⊓ Q.W a.1)) *ᵥ
          fun k => valR y ((H a.1).U a.2) ((Q.σ a.1 k).f a.2) := by
    intro a K _ y h
    funext i
    have hy := hin a K y h
    rw [valR_eq _ _ h]
    refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [map_mul, ← valR_eq _ _ h, ← valR_eq _ _ h]
    refine congrArg₂ (fun a b : K => a * b) ?_ ?_
    · rw [valR_appLE _ _ _ h, Category.assoc]
      rfl
    · rw [valR_res _ _ h, ← valR_appLE y (jj a.1) ((jj a.1).preimage_image_eq _).ge hy, ← CommRingCat.comp_apply,
        Scheme.Hom.appIso_inv_appLE]
      exact valR_res y le_rfl hy _
  have hne : ∀ (a : A) (K : Type) [Field K] (y : Sp K ⟶ Q.P.left), ⊤ ≤ y ⁻¹ᵁ V a →
      ((W ⊓ Q.W a.1 : M.Z.Opens) : Set M.Z).Nonempty := fun a K _ y h =>
    ⟨_, le1 a (h (x := IsLocalRing.closedPoint K) trivial)⟩
  obtain ⟨g, T, hT⟩ := GlobalTheory.T.exists_lineBundle_sections_of_unimodular_tuples Q.P.left A S.J V t (fun a p hp => by
    obtain ⟨K, _, y, -, hy⟩ := exists_pt p
    obtain ⟨y, rfl⟩ := exists_lift y _ ((hy _).2 (le0 a hp.1))
    have h := (hy _).2 hp
    obtain ⟨m', hm'⟩ := hu a.1
    have h1 := isUnit_map_valR (y ≫ jj a.1 ≫ Q.P.hom) (le_preimage_comp (y ≫ jj a.1) Q.P.hom (le1 a) h) hm'
    have h2 := crd_ne_zero (by simpa using (Q.imm a.1).1) (crd_chart (Q.σ a.1) y a.2 (hin a K y h))
    have h3 : (fun i => valR (y ≫ jj a.1) (V a) (t a i)) ≠ 0 := by
      rw [hval a K y h]
      exact fun e => h2 ((Matrix.mulVec_injective_of_isUnit h1) (e.trans (Matrix.mulVec_zero _).symm))
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h3
    exact TopologicalSpace.Opens.mem_iSup.2
      ⟨i, (hy _).1 ((le_preimage_basicOpen_iff _ h _).2 (Ne.isUnit hi))⟩) (fun a a' i j => by
    obtain ⟨K, _, y, e, hy⟩ := exists_pt (genericPoint Q.P.left)
    refine eq_of_valR_generic y hy _ _ fun h => ?_
    obtain ⟨β, hβ⟩ := exists_hom_generic (y ≫ Q.P.hom) (by
      obtain ⟨p, hp⟩ := hs (genericPoint M.Z)
      rw [← hp]
      exact (congrArg (fun q => Q.P.hom q ⤳ Q.P.hom p) e).mpr
        ((genericPoint_specializes p).map Q.P.hom.continuous))
    obtain ⟨v, hv⟩ := CrdCalc.crd_exists Q.isLB Q.st y
    have key : ∀ a : A, ⊤ ≤ y ⁻¹ᵁ V a → ∃ u : K, ∀ i, valR y (V a) (t a i) = u * (b.map β *ᵥ v) i := by
      intro a h
      obtain ⟨y, rfl⟩ := exists_lift y _ (le_preimage_mono y (inf_le_left.trans (le0 a)) h)
      obtain ⟨u, hu⟩ := exists_unit_generic Q a.1 (hne a K _ h) (hm _ (hne a K _ h)) y β
        (by simpa only [Category.assoc] using hβ) (crd_chart (Q.σ a.1) y a.2 (hin a K y h)) hv
      exact ⟨u, fun i => congrFun ((hval a K y h).trans hu) i⟩
    obtain ⟨u, hu⟩ := key a (le_preimage_mono y inf_le_left h)
    obtain ⟨u', hu'⟩ := key a' (le_preimage_mono y inf_le_right h)
    rw [valR_mul _ _ h, valR_mul _ _ h, valR_res _ _ h, valR_res _ _ h, valR_res _ _ h, valR_res _ _ h,
      hu, hu, hu', hu']
    ring)
  refine ⟨⟨A, V, g⟩, T, fun i => iSup_le fun a => (Q.P.left.basicOpen_le _).trans inf_le_right, ?_⟩
  rintro l K _ y w hW ⟨j, c, hj, hw⟩
  have h : ⊤ ≤ (y ≫ jj l) ⁻¹ᵁ V ⟨l, j⟩ := fun z hz => ⟨⟨y z, hj hz, rfl⟩, hW hz⟩
  refine ⟨⟨l, j⟩, c, h, fun i => ?_⟩
  have e : w = (c : K) • fun k => valR y ((H l).U j) ((Q.σ l k).f j) := funext hw
  rw [hT, e, Matrix.mulVec_smul]
  exact congrArg ((c : K) * ·) (congrFun (hval ⟨l, j⟩ K y h) i).symm
end GlobalTheory.ZH.SecCoord
