-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.ChartEig.pt_linear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:20:05.612498+00:00
-- url     : https://prove2.me/submissions/553d73b1-27fa-436d-af8c-609f416eba2a

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_1c.hex_cf.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NineGeoU
import Definitions.hex_9c.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptAwayFromPrimesStatement
import Definitions.hex_2a.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspCorrespondenceBoundStatement
import Definitions.hex_d1.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FamilyExpDerivativeLie
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_22.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueSemilinearStatement
import Definitions.hex_b4.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChangeStatement
import Definitions.hex_c5.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPushAlongMap
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_3b.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsEigAtIffOfIsDerivAt0
import Definitions.hex_0a.hex_c2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsValueBasis
import Definitions.hex_30.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianFamilyHodgeLattice
import Theorems.hex_6d.hex_88.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_ChartEig_isDerivAt0_all
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_a3.hex_e2.Thm_GlobalTheory_CM_Ell_HasPeriod_unique
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_65.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_unique
import Theorems.hex_58.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_unique
import Theorems.hex_20.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_Flat_SameVec_unique
import Theorems.hex_d2.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_unique
import Theorems.hex_96.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_unique
import Theorems.hex_c7.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_unique
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_ff.hex_58.Thm_GlobalTheory_DerivEig_isDerivAt_of_comp_linear
import Theorems.hex_38.hex_b7.Thm_GlobalTheory_FibreDeriv_isDerivAt0_iff
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_64.hex_eb.Thm_GlobalTheory_HolHom_HolAt_precomp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_c8.hex_ee.Thm_GlobalTheory_HolHom_IsDerivAt_unique
import Theorems.hex_b2.hex_39.Thm_GlobalTheory_HolHom_holAt_of_isHolTo
import Theorems.hex_dc.hex_ae.Thm_GlobalTheory_HolHom_isDerivAt0_iff
import Theorems.hex_13.hex_a8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_Presents_unique
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_88.hex_3a.Thm_GlobalTheory_PeriodCompare_isDerivAt0_iff
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_13.hex_a5.Thm_GlobalTheory_SecRingIso_Corresp_unique
import Theorems.hex_74.hex_bd.Thm_GlobalTheory_SecRingIso_FnCorresp_unique
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9e.hex_c5.Thm_GlobalTheory_TorusUnit_IsCharNear_unique
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.ChartEig
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G] {g n : ℕ}
  {M : LieModel G (𝟙 (Sp R)) (Fin g → R)} {B : Set (Fin n → ℂ)} {ψ : (Fin n → ℂ) → (R →+* ℂ)}
namespace GlobalTheory.CompanionTheory.Ar.Cusp.ChartEig
theorem _root_.solution (e : Flat.FamExp G M B ψ) {b : Fin n → ℂ} (hb : b ∈ B)
    (N : LieModel G (spMap (ψ b)) (Fin g → ℂ))
    (hN : ∀ u : Fin g → R, (N.pt (fun k => ψ b (u k))).left =
      spMap (GlobalTheory.CompanionTheory.Ar.dualMap (ψ b)) ≫ (M.pt u).left)
    (f : G ⟶ G) (L : Module.End ℂ (Fin g → ℂ)) (hL : ∀ x, e.ex b (L x) = e.ex b x ≫ f) (x : Fin g → ℂ) :
    N.pt (L x) = N.pt x ≫ f := by
  have hhol : GlobalTheory.HolHom.HolAt (fun z => (e.ex b z).left) 0 := by
    let c : (Fin n → ℂ) × (Fin g → ℂ) → (Sp ℂ ⟶ G.left) := fun bz => (e.ex bz.1 bz.2).left
    have h1 : GlobalTheory.HolHom.HolAt c (b, 0) := GlobalTheory.HolHom.holAt_of_isHolTo e.hol ⟨hb, trivial⟩
    have hk : DifferentiableAt ℂ (fun z : Fin g → ℂ => (b, z)) 0 :=
      (differentiableAt_const b).prodMk differentiableAt_id
    exact GlobalTheory.HolHom.HolAt.precomp (c := c) (k := fun z : Fin g → ℂ => (b, z)) (z := 0) h1 hk
  have hv := (GlobalTheory.HolHom.isDerivAt0_iff _ _ _).1 (isDerivAt0_all e hb N hN x)
  have e1 := hv.comp f.left
  let L' : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ) := LinearMap.toContinuousLinearMap L
  have e2 : (fun t => (e.ex b t).left ≫ f.left) = fun t => (e.ex b (L' t)).left := by
    funext t
    rw [← Over.comp_left]
    show _ = (e.ex b (L t)).left
    rw [hL]
  rw [e2] at e1
  have e3 := GlobalTheory.DerivEig.isDerivAt_of_comp_linear hhol L' e1
  have e4 := (GlobalTheory.HolHom.isDerivAt0_iff _ _ _).1 (isDerivAt0_all e hb N hN (L x))
  exact Over.OverMorphism.ext (e4.unique e3)
end GlobalTheory.CompanionTheory.Ar.Cusp.ChartEig
