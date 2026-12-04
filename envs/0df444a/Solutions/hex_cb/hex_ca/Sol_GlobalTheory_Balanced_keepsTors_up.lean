-- Prove2me | solution 1 for GlobalTheory.Balanced.keepsTors_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:17:20.52056+00:00
-- url     : https://prove2.me/submissions/983e85fb-5fd6-415b-bc70-81bc60bbb8e4

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_5e.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PeriodicValuation
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_7b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsAddInjective
import Definitions.hex_68.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsNsmulAndNeg
import Definitions.hex_25.hex_da.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_MemOfNonempty
import Definitions.hex_d5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardQuotientKTorsionPairs
import Definitions.hex_2d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AdicBaseEmbedsValuationAlgebraicClosure
import Definitions.hex_26.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationEndomorphismsToCompleteDvrStatement
import Definitions.hex_dc.hex_31.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformizationEndomorphismCalculusStatement
import Definitions.hex_2a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEndomorphismActionUniformizationDataStatement
import Definitions.hex_38.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionPointEndomorphismImageEqMovedGtPointStatement
import Definitions.hex_cf.hex_91.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EndomorphismTorusExtensionPeriodOfAdjointStatement
import Definitions.hex_54.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUInvariantUnderFieldEmbeddingStatement
import Definitions.hex_c3.hex_34.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionIdentificationWithPairingStatement
import Definitions.hex_44.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationAdjointEndomorphismsCommute
import Theorems.hex_ef.hex_88.Thm_GlobalTheory_Balanced_exists_actHom
import Theorems.hex_93.hex_55.Thm_GlobalTheory_Balanced_keepsIota_up
import Theorems.hex_19.hex_b6.Thm_GlobalTheory_Balanced_exists_equiv_qkExt
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_04.hex_f3.Thm_GlobalTheory_Balanced_act_gtExt
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_b3.hex_36.Thm_GlobalTheory_T_qkToAkU_iff_galois_equivariant
import Theorems.hex_1e.hex_32.Thm_GlobalTheory_T_uniformisation_torsion_identification_with_pairing
import Theorems.hex_0d.hex_15.Thm_GlobalTheory_TorusExt_isIota_iff_eq
import Theorems.hex_c6.hex_5f.Thm_GlobalTheory_TorusExt_isIota_iota
import Theorems.hex_24.hex_94.Thm_GlobalTheory_TorusExt_qkExt_iff
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.Balanced
open GlobalTheory.TorusExt
attribute [local instance] gtGroup
variable (hL : LL) {R : Type} [CommRing R] [IsDomain R] [CharZero R] {I : Ideal R} (hR : AdmBase R I) {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
  (hG : IsSemiAbelian G) {U : Unif I D A G} (E : EndU U.toUnifPre) {h : D.toPre.X →+ D.toPre.X}
  {F F' : Type} [Field F] [IsAlgClosed F] [Algebra (FractionRing R) F] [Field F'] [IsAlgClosed F']
  [Algebra (FractionRing R) F']
variable (σ : F →ₐ[FractionRing R] F')
include hL hR hG σ
namespace GlobalTheory.Balanced
theorem _root_.solution (H₁ : KeepsIota E h F) (H : KeepsTors E h F) : KeepsTors E h F' := fun k hk p p' x hy ha hx => by
  have hB := D.tau_bimult
  have X := GlobalTheory.T.qkToAkU_iff_galois_equivariant hL R I hR D A G hG U F F' σ k hk
  obtain ⟨α, hα⟩ := exists_actHom hL hR hG E F
  obtain ⟨α', hα'⟩ := exists_actHom hL hR hG E F'
  obtain ⟨f, hf, -⟩ := GlobalTheory.T.uniformisation_torsion_identification_with_pairing hL R I hR D A G hG U F k hk
  obtain ⟨f', hf', -, he', -⟩ := GlobalTheory.T.uniformisation_torsion_identification_with_pairing hL R I hR D A G hG U F' k hk
  obtain ⟨q, hq⟩ := exists_equiv_qkExt hL hR σ k hk p
  have hι : ∀ y, α (iota hB F y) = iota hB F (h y) := fun y =>
    (isIota_iff_eq hB _ _).1 (H₁ y _ _ (isIota_iota hB y) ((hα _ _).2 rfl))
  have hι' : ∀ y, α' (iota hB F' y) = iota hB F' (h y) := fun y =>
    (isIota_iff_eq hB _ _).1 (keepsIota_up hL hR hG E σ H₁ y _ _ (isIota_iota hB y) ((hα' _ _).2 rfl))
  let q' : QkPt D.toPre F k := qkMk hB (h q.y) (α q.g) (by rw [← map_nsmul, qk_nsmul hB, hι])
  have a := H k hk q q' (f q) rfl ((hα _ _).2 rfl) ((hf _ _).2 rfl)
  have b : extPt σ (f q) = x := ((hf' _ _).1 ((X q _ (f q) _ ((qkExt_iff hB _ (hom_comp σ) _ _).2 rfl) rfl).1
    ((hf _ _).2 rfl))).trans (((he' _ _).2 hq).trans ((hf' _ _).1 hx).symm)
  have c := (hf' _ _).1 ((X q' _ _ (extPt σ (f q) ≫ E.aA) ((qkExt_iff hB _ (hom_comp σ) _ _).2 rfl)
    (Category.assoc _ _ _)).1 a)
  rw [b] at c
  refine (hf' _ _).2 (c.trans ((he' _ _).2 ?_))
  obtain ⟨z, hz, hg⟩ := (equiv_iff hB _ _).1 hq
  refine (equiv_iff hB _ _).2 ⟨h z, ?_, ?_⟩
  · rw [hy, hz, map_add, map_nsmul]; rfl
  · rw [(hα' _ _).1 ha, hg, map_add, hι']
    exact congrArg (· + _) ((hα' _ _).1 (act_gtExt σ.toRingHom (hom_comp σ) E ((hα q.g _).2 rfl))).symm
end GlobalTheory.Balanced
