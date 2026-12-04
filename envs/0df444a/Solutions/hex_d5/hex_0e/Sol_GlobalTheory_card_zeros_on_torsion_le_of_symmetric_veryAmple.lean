-- Prove2me | solution 1 for GlobalTheory.card_zeros_on_torsion_le_of_symmetric_veryAmple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:00:12.920566+00:00
-- url     : https://prove2.me/submissions/a0cc5df1-0f18-4ef6-b68b-52897a9a6146

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_6c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsMulMemAdjoinOfMemPowRange
import Definitions.hex_96.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_RingKrullDimQuotientLeOne
import Definitions.hex_ba.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsSectionRing
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_RingKrullDimOfEtaleMvPolynomial
import Definitions.hex_12.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsIntegralOfIsAbelianSchemeField
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_CardZerosOnTorsionCosetLe
import Definitions.hex_3b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MulAPullbackIsoPowSqSymmetricAbelianVarietyStatement
import Definitions.hex_7e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CardZerosOnTorsionLeOfSymmetricVeryAmple
import Theorems.hex_91.hex_42.Thm_GlobalTheory_TorsionZero_card_fibre_zeros_le_of_growth
import Theorems.hex_7a.hex_09.Thm_GlobalTheory_TorsionZero_nonzeroLocus_secOne
import Theorems.hex_9e.hex_1d.Thm_GlobalTheory_TorsionZero_secOne_ratio
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_fb.hex_d4.Thm_GlobalTheory_SectionRing_exists_sectionRing
import Theorems.hex_9e.hex_19.Thm_GlobalTheory_SmoothDim_ringKrullDim_affineOpen
import Theorems.hex_23.hex_cd.Thm_GlobalTheory_T_mulA_pullback_iso_pow_sq_symmetric_abelianVariety
import Theorems.hex_54.hex_ad.Thm_GlobalTheory_TorsionZero_finite_pow_eq
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_78.hex_b3.Thm_GlobalTheory_exists_sec_nonzeroLocus_eq_of_lbIso
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_c8.hex_af.Thm_GlobalTheory_nonzeroLocus_secCast
import Theorems.hex_cd.hex_98.Thm_GlobalTheory_nonzeroLocus_secOfPowOne
import Theorems.hex_1c.hex_a8.Thm_GlobalTheory_nonzeroLocus_secPull
import Theorems.hex_9d.hex_28.Thm_GlobalTheory_polAV_isIntegral_of_isAlgClosed
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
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
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZV
open GlobalTheory
open TorsionZero
namespace GlobalTheory
theorem _root_.solution :
    Out.Laws → Out.Laws2 → ∀ (K : Type) [Field K] [IsAlgClosed K] (P : Out.PolAV (Sp K)) (M : LB P.A.left) (σ : Type) [Finite σ] (th : σ → M.Sec) (C d k : ℕ), M.IsLB → SymB M → VAmp P.A.hom M th → (∀ e ≥ 1, ∃ r ≤ (C * e) ^ P.g, SectionsHaveFiniteDimension P.A.hom (lbPow M e) r) → 1 ≤ P.g → (k : K) ≠ 0 → ∀ s : (lbPow M d).Sec, (∃ j, s.f j ≠ 0) → Nat.card {x : Out.baseOver (Sp K) ⟶ P.A // x ^ k = 1 ∧ ¬ ⊤ ≤ x.left ⁻¹ᵁ Out.nonzeroLocus s} ≤ C ^ P.g * P.g.factorial * d * k ^ (2 * P.g - 2) := by
  intro hL _ K _ _ P M σ _ th C d k hM hsym hva hgrow hg hk u hu
  have := polAV_isIntegral_of_isAlgClosed K P
  obtain ⟨R, _, _, _, 𝒜, _, Φ, -, -, -, hρ⟩ := SectionRing.exists_sectionRing K P.A.left P.A.hom M hM
  choose ρ hρc hρ using hρ
  obtain ⟨hcov, hs⟩ := hva
  choose haff r hr hgen using hs
  obtain ⟨m, ⟨E⟩⟩ := Finite.exists_equiv_fin σ
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h => hk (by rw [h, Nat.cast_zero])
  have hcard := (hL.mulN (Sp K) P k hk1).2.2.2.2 K (𝟙 _) hk
  have e : ∀ z : Out.baseOver (Sp K) ⟶ P.A, z ^ k = z ≫ Out.mulA P.A k := fun z =>
    (congrArg (· ^ k) (Category.comp_id z).symm).trans (MonObj.comp_pow (𝟙 P.A) k z).symm
  have key := card_fibre_zeros_le_of_growth P.A.hom hM Φ ρ hρc hρ (N := 1) (B := C) (d := d) (a := k ^ 2) hg
    le_rfl (fun i => secOne (th (E.symm i))) (fun i => Out.nonzeroLocus (th (E.symm i)))
    (funext fun i => nonzeroLocus_secOne _)
    ((E.symm.iSup_comp (g := fun i => Out.nonzeroLocus (th i))).trans hcov) (fun i => haff _)
    (fun i j => r (E.symm i) (E.symm j)) (fun i j => secOne_ratio _ _ _ _ (hr _ _)) (fun i f => ?_)
    (SmoothDim.ringKrullDim_affineOpen K P.A.left P.A.hom P.g P.smoothDim)
    (fun n hn => ?_) (Pt := Out.baseOver (Sp K) ⟶ P.A) (fun z => z.left) (fun z => Over.w z)
    (fun z w h => Over.OverMorphism.ext h) (fun z hz => ⟨Over.homMk z hz, rfl⟩) (fun z => z ^ k) 1
    (finite_pow_eq (by rw [hcard]; exact pow_ne_zero _ (by omega)) 1) (fun h => ?_)
    (secCast (Nat.one_mul d).symm u) hu
  · rwa [← pow_mul, show 2 * (P.g - 1) = 2 * P.g - 2 by omega] at key
  · obtain ⟨F, hF⟩ := hgen (E.symm i) f
    refine ⟨MvPolynomial.rename E F, hF.trans ?_⟩
    rw [MvPolynomial.eval₂_rename]
    congr 1
    funext j
    simp
  · rw [Nat.one_mul]
    obtain ⟨l, hl, c, hc⟩ := hgrow n hn
    exact ⟨l, hl, c, fun t => (hc t).exists⟩
  · obtain ⟨h', hh'⟩ := exists_sec_nonzeroLocus_eq_of_lbIso (isLB_lbPow hM (k ^ 2)) (pull_isLB hM _)
      (LBIso.symm (GlobalTheory.T.mulA_pullback_iso_pow_sq_symmetric_abelianVariety K P M k hM hsym)) (secPull (secOfPowOne h) (Out.mulA P.A k).left)
    refine ⟨secCast (Nat.one_mul _).symm h', fun z => ?_⟩
    rw [nonzeroLocus_secCast, hh', nonzeroLocus_secPull, nonzeroLocus_secOfPowOne]
    beta_reduce
    rw [e z]
    rfl
end GlobalTheory
