-- Prove2me | solution 1 for GlobalTheory.SiegelPointUnique.TriplePB.comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:39:31.994119+00:00
-- url     : https://prove2.me/submissions/6481a50e-c5dc-4293-b010-64ce3b21c3e9

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_10.hex_04.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsIsoOfSamePeriodMatrixLevelStatement
import Definitions.hex_f5.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIdCompCancel
import Definitions.hex_fb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPrePullbackPrincipalRingChange
import Definitions.hex_13.hex_de.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymplecticFormBasisChange
import Definitions.hex_84.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SiegelFamilyComplexPointEqOfSamePeriodMatrix
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_c6.hex_f0.Thm_GlobalTheory_SiegelPullComp_iso_pull
import Theorems.hex_c5.hex_ef.Thm_GlobalTheory_SiegelPullComp_iso_pull_pull
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
noncomputable section
open GlobalTheory GlobalTheory.SiegelPointUnique
open GlobalTheory.SiegelPullComp
variable {J : Type} {S S' S'' : Scheme.{0}} {A : Over S} [GrpObj A] {P : LB (A ⊗ A).left}
  {lev : J → (𝟙_ (Over S) ⟶ A)} {A' : Over S'} [GrpObj A'] {P' : LB (A' ⊗ A').left}
  {lev' : J → (𝟙_ (Over S') ⟶ A')} {A'' : Over S''} [GrpObj A''] {P'' : LB (A'' ⊗ A'').left}
  {lev'' : J → (𝟙_ (Over S'') ⟶ A'')} {f : S' ⟶ S} {f' : S'' ⟶ S'}
namespace GlobalTheory.SiegelPointUnique
namespace TriplePB
theorem _root_.solution (hP : P.IsLB) (hP' : P'.IsLB) (hP'' : P''.IsLB) (m : TriplePB A' P' lev' A P lev f)
    (m' : TriplePB A'' P'' lev'' A' P' lev' f') : TriplePB A'' P'' lev'' A P lev (f' ≫ f) := by
  obtain ⟨φ, φ₂, hφ, hs, hw, hl⟩ := m
  obtain ⟨ψ, ψ₂, hψ, hs', hw', hl'⟩ := m'
  refine ⟨ψ ≫ φ, ψ₂ ≫ φ₂, hψ.comp hφ, ⟨?_, ?_⟩, ?_, fun a => ?_⟩
  · rw [Category.assoc, hs.1, ← Category.assoc, hs'.1, Category.assoc]
  · rw [Category.assoc, hs.2, ← Category.assoc, hs'.2, Category.assoc]
  · exact (hw'.trans hP'' (pull_isLB hP' _) (pull_isLB (pull_isLB hP _) _) (iso_pull ψ₂ hw)).trans
      hP'' (pull_isLB (pull_isLB hP _) _) (pull_isLB hP _) (iso_pull_pull hP φ₂ ψ₂)
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ) (hl' a)).trans ((Category.assoc _ _ _).trans
      ((congrArg (f' ≫ ·) (hl a)).trans (Category.assoc _ _ _).symm)))
end TriplePB
end GlobalTheory.SiegelPointUnique
