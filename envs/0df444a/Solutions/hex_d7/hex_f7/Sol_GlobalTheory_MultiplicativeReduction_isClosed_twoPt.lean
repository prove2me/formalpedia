-- Prove2me | solution 1 for GlobalTheory.MultiplicativeReduction.isClosed_twoPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:12:01.070192+00:00
-- url     : https://prove2.me/submissions/de3dd8fc-c319-4b77-a4af-61635bebdfb5

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_OpensRangeChartYSupOpensRangeChartZ
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_80.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_OverHomEqIffForallIsAlgClosedAlgebra
import Definitions.hex_89.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TopLePtHomPreimageSmoothOpenIff
import Definitions.hex_8c.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPointEquivSmoothLocus
import Definitions.hex_39.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LiftMulHomPullbackFst
import Definitions.hex_67.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyTorusExtensionSplitTorus
import Definitions.hex_01.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_MemCoordOpenTwoIffNotMemRangeZero
import Definitions.hex_85.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPullbackSectionNonzeroLocus
import Definitions.hex_13.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSecGeneratesSpecialFibre
import Definitions.hex_d4.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCubicalSymmetricExtension
import Definitions.hex_53.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSemiAbelianPolarised
import Theorems.hex_73.hex_f1.Thm_GlobalTheory_MultiplicativeReduction_isUnimodularSol_twoPt
import Theorems.hex_4d.hex_03.Thm_GlobalTheory_MultiplicativeReduction_nonsingular_twoPt
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_36.hex_37.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineX
import Theorems.hex_d6.hex_3c.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineY
import Theorems.hex_02.hex_14.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_algebraMap
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_b8.hex_fe.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_algebraMap
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originW
import Theorems.hex_4c.hex_dc.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originZ
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.MultiplicativeReduction
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.WeierstrassCurve
namespace GlobalTheory.MultiplicativeReduction
theorem _root_.solution {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {a : V}
    (ha : a ∈ IsLocalRing.maximalIdeal V) (W : WeierstrassCurve V) (hW : W = ⟨1, 0, 0, a, 0⟩) (U : (scheme W).Opens)
    (hU : ∀ (k : Type) [Field k] (ρ : V →+* k) (P : Fin 3 → k) (h : IsUnimodularSol (W.map ρ) P),
      ⊤ ≤ ptHom W ρ P h ⁻¹ᵁ U ↔ (W.map ρ).toProjective.Nonsingular P)
    (x : Spec (.of (FractionRing V)) ⟶ U.toScheme) (h : IsUnimodularSol (W.map (algebraMap V _)) ![0, 0, 1])
    (hx : x ≫ U.ι = ptHom W (algebraMap V _) ![0, 0, 1] h) : IsClosed (Set.range x) := by
  subst hW
  let σ := ptHom _ (RingHom.id V) ![0, 0, 1] (isUnimodularSol_twoPt a _)
  have hσ : ∀ (k : Type) [CommRing k] (ρ : V →+* k),
      Spec.map (CommRingCat.ofHom ρ) ≫ σ = ptHom _ ρ ![0, 0, 1] (isUnimodularSol_twoPt a _) := fun k _ ρ =>
    (SpecMap_ptHom _ _ _ _ ρ).trans (ptHom_congr _ _ _ _ (RingHom.comp_id ρ) (by ext i; fin_cases i <;> simp) _)
  have hs : σ ≫ toSpec _ = 𝟙 _ := (ptHom_toSpec ..).trans (Spec.map_id _)
  have : IsClosedImmersion (σ ≫ toSpec _) := by rw [hs]; infer_instance
  have : IsClosedImmersion σ := IsClosedImmersion.of_comp σ (toSpec _)
  have hx' : x ≫ U.ι = jK V ≫ σ := hx.trans (hσ _ _).symm
  have e : Set.range x = U.ι ⁻¹' Set.range σ := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      exact ⟨jK V z, (congrArg (fun q => q z) hx').symm⟩
    · rintro y ⟨p, hp⟩
      by_cases h0 : p.asIdeal = ⊥
      · have hj : jK V (IsLocalRing.closedPoint _) = p := by
          refine PrimeSpectrum.ext ?_
          rw [h0]
          change Ideal.comap (algebraMap V (FractionRing V)) (IsLocalRing.maximalIdeal _) = ⊥
          rw [IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot, ← RingHom.injective_iff_ker_eq_bot]
          exact IsFractionRing.injective _ _
        refine ⟨IsLocalRing.closedPoint _, U.ι.isOpenEmbedding.injective ?_⟩
        rw [← hp, ← hj]
        exact congrArg (fun q => q (IsLocalRing.closedPoint _)) hx'
      · exfalso
        have hm : p.asIdeal = IsLocalRing.maximalIdeal V :=
          IsLocalRing.eq_maximalIdeal (Ring.DimensionLEOne.maximalOfPrime h0 p.isPrime)
        refine (nonsingular_twoPt a (IsLocalRing.residue V)).1 ((hU _ _ _ (isUnimodularSol_twoPt a _)).1 ?_)
          ((IsLocalRing.residue_eq_zero_iff a).2 ha)
        rw [← hσ]
        intro z _
        have hz : Spec.map (CommRingCat.ofHom (IsLocalRing.residue V)) z = p := by
          refine PrimeSpectrum.ext ?_
          rw [hm]
          change Ideal.comap (IsLocalRing.residue V) z.asIdeal = _
          have := z.isPrime
          rw [Ideal.eq_bot_of_prime z.asIdeal, ← RingHom.ker_eq_comap_bot, IsLocalRing.ker_residue]
        change σ (Spec.map (CommRingCat.ofHom (IsLocalRing.residue V)) z) ∈ U
        rw [hz, hp]
        exact y.2
  rw [e]
  exact σ.isClosedEmbedding.isClosed_range.preimage U.ι.continuous
end GlobalTheory.MultiplicativeReduction
