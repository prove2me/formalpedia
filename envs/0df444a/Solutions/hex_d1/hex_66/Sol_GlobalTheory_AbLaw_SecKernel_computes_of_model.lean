-- Prove2me | solution 1 for GlobalTheory.AbLaw.SecKernel.computes_of_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:14:39.429271+00:00
-- url     : https://prove2.me/submissions/1e44c0f3-19cd-4cb4-997b-3c77e971ee8f

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_9b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CoordOfHasWeight
import Definitions.hex_73.hex_81.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsKernelVector
import Definitions.hex_31.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_TrivBasicOpenOfTrivFibre
import Definitions.hex_d8.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_VeryAmpleCompactQuasiSeparatedAffineCharts
import Definitions.hex_f8.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ThreeTermComplexOfProjectiveCechModel
import Definitions.hex_0a.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechLBHomologyFiniteOfAffineCover
import Definitions.hex_59.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProjByBaseChange
import Definitions.hex_c5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UnifPreGenericFibreSurjectiveAppTopAndIsIntegral
import Definitions.hex_4d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CechLBExactAtOfDimLt
import Definitions.hex_fa.hex_96.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CechComplexAcyclicPrimitiveNontrivialAlgClosedStatement
import Definitions.hex_74.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPerfectFreeFiniteComplex
import Theorems.hex_ab.hex_a8.Thm_GlobalTheory_KernelYoneda_bijOn_basis
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_96.hex_53.Thm_GlobalTheory_AbLaw_CechOne_secKerEquiv_val
import Theorems.hex_8f.hex_93.Thm_GlobalTheory_AbLaw_PerfOfModel_coord_termMap_sum
import Theorems.hex_67.hex_f4.Thm_GlobalTheory_AbLaw_PerfOfModel_iSup_preimage
import Theorems.hex_e8.hex_83.Thm_GlobalTheory_AbLaw_PerfOfModel_termMap_bijOn
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GtBaseChange_HasWeight_baseChange
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_21.hex_b3.Thm_GlobalTheory_bijOn_ker_and_exact_of_quasiIso_baseChange
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_b2.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_rs_rs
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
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
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.AbLaw.SecKernel
open GlobalTheory.KernelYoneda TensorProduct
variable {A : Type} [CommRing A] {X : Scheme.{0}}
variable {f : X ⟶ Spec (CommRingCat.of A)} {M : LB X}
open PerfOfModel
namespace GlobalTheory.AbLaw.SecKernel
theorem _root_.solution {κ : Type} [LinearOrder κ] [Fintype κ] {D : κ → X.Opens}
    {K : CochainComplex (ModuleCat.{0} A) ℕ} (φ : K ⟶ cechLB f M D) (hM : M.IsLB) (hc : ⨆ i, D i = ⊤)
    (hD : ∀ I : Finset κ, I.Nonempty → IsAffineOpen (⨅ i ∈ I, D i))
    (hq : ∀ (R : Type) [CommRing R] [Algebra A R], QuasiIso
      (((ModuleCat.extendScalars.{0, 0, 0} (algebraMap A R)).mapHomologicalComplex _).map φ))
    {a b : ℕ} (b₀ : Module.Basis (Fin a) A (K.X 0)) (b₁ : Module.Basis (Fin b) A (K.X 1)) :
    Computes f M (LinearMap.toMatrix b₀ b₁ (K.d 0 1).hom)
      (fun p : κ × M.ι => (⨅ i ∈ ({p.1} : Finset κ), D i) ⊓ M.U p.2) (fun p => p.2)
      (fun _ => inf_le_right)
      (fun k p => SecOnR.coord (f := f) ((φ.f 0).hom (b₀ k) ⟨{p.1}, Finset.card_singleton _⟩) p.2) := by
  intro R _ g Y' π f' H
  letI := g.toAlgebra
  have B := ((termMap_bijOn hM H hD).comp
    (bijOn_ker_and_exact_of_quasiIso_baseChange A R K _ φ (hq R)).1).comp
      (bijOn_basis b₀ b₁ (K.d 0 1).hom R)
  let S := CechOne.secKerEquiv (M.pull π) f' (iSup_preimage π hc)
  refine ⟨(B.equiv _).trans S.symm.toEquiv, fun v p => ?_⟩
  have hv : (S (S.symm (B.equiv _ v))).1 =
      termMap M D H.w 0 (∑ k, v.1 k ⊗ₜ[A] (φ.f 0).hom (b₀ k)) := by
    rw [S.apply_symm_apply]
    change termMap M D H.w 0 ((φ.f 0).hom.baseChange R (∑ k, v.1 k ⊗ₜ[A] b₀ k)) = _
    rw [map_sum ((φ.f 0).hom.baseChange R)]
    rfl
  have hle : π ⁻¹ᵁ ((⨅ i ∈ ({p.1} : Finset κ), D i) ⊓ M.U p.2) ≤
      (⨅ i ∈ ({p.1} : Finset κ), π ⁻¹ᵁ D i) ⊓ (M.pull π).U fun _ => p.2 :=
    le_inf ((π.preimage_mono inf_le_left).trans (preimage_biInf D π _).le)
      (le_pull M π inf_le_right)
  refine Eq.trans ?_ (coord_termMap_sum H.w v.1 (fun k => (φ.f 0).hom (b₀ k))
    ⟨{p.1}, Finset.card_singleton _⟩ p.2 hle)
  rw [← hv, CechOne.secKerEquiv_val]
  exact (rs_rs inf_le_right hle _).symm
end GlobalTheory.AbLaw.SecKernel
