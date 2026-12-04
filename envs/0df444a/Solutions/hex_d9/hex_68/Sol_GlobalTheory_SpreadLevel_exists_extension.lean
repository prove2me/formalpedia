-- Prove2me | solution 1 for GlobalTheory.SpreadLevel.exists_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:13:41.366137+00:00
-- url     : https://prove2.me/submissions/cc80d04a-fcf4-4ec9-bac6-30d06baf03e9

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_42.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsClopenWeilIsIff
import Definitions.hex_cb.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueSectionOfDense
import Definitions.hex_2e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MorphismsGenericSpreadOut
import Definitions.hex_fe.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelEndomorphismsSpreadOverBasicOpen
import Theorems.hex_a8.hex_9a.Thm_GlobalTheory_SpreadLevel_pushHom_bijective
import Theorems.hex_a0.hex_fa.Thm_GlobalTheory_SpreadLevel_map_linComb
import Theorems.hex_1c.hex_d3.Thm_GlobalTheory_SpreadLevel_unitS_comp
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_75.hex_a7.Thm_GlobalTheory_ExtUnique_hom_ext_of_dominant
import Theorems.hex_ea.hex_00.Thm_GlobalTheory_ExtUnique_isMonHom_of_isGrpPullback
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_f8.hex_7c.Thm_GlobalTheory_exists_clopen_weilIs_iff
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_80.hex_e8.Thm_GlobalTheory_torsion_basis_of_dense
import Theorems.hex_d8.hex_11.Thm_GlobalTheory_weilIs_grpPullback_of_comm
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.SpreadLevel
namespace GlobalTheory.SpreadLevel
theorem _root_.solution (hL : Out.Laws) {o : Type} [CommRing o] {g k : ℕ} {J : Type} {b : TBase o k}
    {K : Type} [Field K] {S : Scheme.{0}} [PreconnectedSpace S] (s : S ⟶ Sp o) (j : Sp K ⟶ S) [QuasiCompact j]
    [IsSchemeTheoreticallyDominant j] {sK : Sp K ⟶ Sp o} (hs : j ≫ s = sK) (hk : 0 < k)
    (hζ : unitS s b.ζ ^ k = 1) (t : TObj g k J b sK)
    (P : Out.PolAV S) (φ : t.A.left ⟶ P.A.left) (hg : P.g = g) (hφ : IsGrpPullback t.A P.A j φ)
    (hφL : LBIso t.L (P.L.pull φ)) (p : Fin (2 * g) → (Out.baseOver S ⟶ P.A))
    (hp : ∀ i, (t.pt i).left ≫ φ = j ≫ (p i).left) (a : J → (P.A ⟶ P.A))
    (ha : ∀ i, (t.act i).left ≫ φ = φ ≫ (a i).left) : ∃ t' : TObj g k J b s, TMap t t' j := by
  subst hs
  have := P.isAb.proper
  have := P.isAb.smooth
  have := P.isAb.comm
  have hku : IsUnit (k : Γ(S, ⊤)) := by
    have := b.unit.map (s.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of o)).inv.hom)
    rwa [map_natCast] at this
  let h : Over.mk ((Out.baseOver (Sp K)).hom ≫ j) ⟶ Out.baseOver S := Over.homMk j (by simp)
  have hpush : ∀ i, pushHom hφ _ (t.pt i) = h ≫ p i := fun i => Over.OverMorphism.ext (hp i)
  have tors : ∀ i, p i ^ k = 1 := fun i => by
    have e : h ≫ (p i ^ k) = h ≫ (1 : Out.baseOver S ⟶ P.A) := by
      have e₁ := map_pow (preHom (G := P.A) h) (p i) k
      have e₂ := map_one (preHom (G := P.A) h)
      refine e₁.trans (Eq.trans ?_ e₂.symm)
      show (h ≫ p i) ^ k = 1
      rw [← hpush, ← map_pow, t.torsion, map_one]
    exact Over.OverMorphism.ext (ExtUnique.hom_ext_of_dominant P.A.hom (by rw [Over.w, Over.w]) j
      (congrArg CommaMorphism.left e))
  refine ⟨{ A := P.A, ab := P.isAb, dim := hg ▸ P.smoothDim, L := P.L, isLB := P.isLB, rigid := P.rigid, sym := P.sym
            ample := P.ample, ktriv := P.ktriv, pt := p, torsion := tors, bij := ?_, pairing := fun i i' => ?_
            act := a, hom := fun i => ?_ }, φ, hφ, hφL, hp, ha⟩
  · refine GlobalTheory.torsion_basis_of_dense S P.A k (2 * g) p (Set.range j) P.isAb hk hku tors j.denseRange ?_
    rintro _ ⟨z, rfl⟩
    let x₀ : Sp (AlgebraicClosure K) ⟶ Sp K := spMap (algebraMap K _)
    have : Subsingleton (Sp K) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
    refine ⟨AlgebraicClosure K, inferInstance, inferInstance, x₀ ≫ j,
      ⟨IsLocalRing.closedPoint _, (Scheme.Hom.comp_apply _ _ _).trans (congrArg j (Subsingleton.elim _ _))⟩,
      fun y hy => ?_⟩
    have hb := pushHom_bijective hφ (Over.mk x₀)
    obtain ⟨y', rfl⟩ := hb.2 y
    have hy' : y' ^ k = 1 := hb.1 (by rw [map_pow, map_one]; exact hy)
    refine (existsUnique_congr fun c => ?_).1 (t.bij _ x₀ y' hy')
    rw [← hb.1.eq_iff, map_linComb]
    refine Eq.congr_left (congrArg (fun q => Out.linComb q _) (funext fun i => Over.OverMorphism.ext ?_))
    show (x₀ ≫ (t.pt i).left) ≫ φ = (x₀ ≫ j) ≫ (p i).left
    rw [Category.assoc, hp, Category.assoc]
  · obtain ⟨U, hU, H⟩ := GlobalTheory.exists_clopen_weilIs_iff hL S P k (Out.baseOver S) (p i) (p i')
      (unitS s b.ζ ^ Out.stdSymp g i i') hk hku (tors i) (tors i')
      (by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ, one_zpow])
    have w := (GlobalTheory.weilIs_grpPullback_of_comm S (Sp K) P.A t.A j φ P.L t.L P.isLB t.isLB hφ hφL (Out.baseOver (Sp K))
      k (t.pt i) (t.pt i') (h ≫ p i) (h ≫ p i') _ (hp i).symm (hp i').symm).1 (t.pairing i i')
    rw [unitS_comp, ← map_zpow] at w
    have hr : Set.range h.left ⊆ U := (H _ h).1 w
    have hall : (U : Set (Out.baseOver S).left) = Set.univ :=
      IsClopen.eq_univ (α := S) ⟨hU, U.isOpen⟩ ⟨_, hr ⟨IsLocalRing.closedPoint K, rfl⟩⟩
    have := (H _ (𝟙 _)).2 (fun y _ => hall ▸ Set.mem_univ y)
    simpa using this
  · have := t.hom i
    exact ExtUnique.isMonHom_of_isGrpPullback hφ hφ (t.act i) (a i) (ha i)
end GlobalTheory.SpreadLevel
