-- Prove2me | solution 1 for GlobalTheory.SymLin.Rep.down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T08:09:23.184344+00:00
-- url     : https://prove2.me/submissions/3c344db5-885d-4a2d-9a1e-8c009d98c32a

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_28.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BiadditiveOfTrivAxes
import Definitions.hex_79.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEquivalenceFiniteEtaleBaseChangeResidueField
import Definitions.hex_43.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsSymmetricLinearisationSquareDiagonalBundle
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_SymLin_Rep_out
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_46.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_of_gm
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.SymLin
variable {X X' Y Y' Y'' : Scheme.{0}}
variable {M : LB X}
open FreeAbelianGroup
namespace GlobalTheory.SymLin
namespace Rep
theorem _root_.solution (hM : M.IsLB) (F : X' ⟶ X) (δ : ℤ) {K : Type} [Fintype K] (φ : K → (Y ⟶ X')) (ε : K → ℤ) {f : Vals M Y}
    (h : Rep M (∑ k, (δ * ε k) • of (φ k ≫ F)) f) :
    ∃ t : LB.Gen (LB.LinComb (LB.LinComb M (K := PUnit) (fun _ => F) (fun _ => δ)) φ ε), t.IsGen ∧
      dn M F δ Y (vals t) = f := by
  obtain ⟨t, ht, rfl⟩ := Rep.out hM _ _ h
  have le : ∀ j : K → PUnit → M.ι, LB.wchart (LB.LinComb M (K := PUnit) (fun _ => F) (fun _ => δ)) φ j ≤
      LB.wchart M (fun k => φ k ≫ F) (fun k => j k PUnit.unit) :=
    fun j y hy => Set.mem_iInter.2 fun k => Set.mem_iInter.1 (Set.mem_iInter.1 hy k) PUnit.unit
  refine ⟨⟨fun j => res (le j) (t.s _)⟩, isGen_of_gm _ fun y j j' hj hj' => ?_, ?_⟩
  · refine (gm_res _ y (le j) hj _).trans ((gen_trans ht (𝟙 Y) y (le j hj) (le j' hj')).trans
      (congrArg₂ (· * ·) (Finset.prod_congr rfl fun k _ => ?_) (gm_res _ y (le j') hj' _).symm))
    refine Eq.trans ?_ (congrArg (· ^ ε k) (gm_linComb M (fun _ : PUnit => F) (fun _ => δ) (𝟙 Y ≫ φ k) y (j k) (j' k)
      (Set.mem_iInter.1 hj k) (Set.mem_iInter.1 hj' k))).symm
    rw [Fintype.prod_unique, zpow_mul, Category.assoc]
  · funext Z r z I
    refine Eq.trans ?_ (val_of t r z I.1 (fun k => I.1 ((r ≫ φ k) ≫ F)) (fun k => by rw [Category.assoc])).symm
    exact gm_res r z (le _) (Set.mem_iInter.2 fun k => Set.mem_iInter.2 fun _ => I.2 ((r ≫ φ k) ≫ F)) _
end Rep
end GlobalTheory.SymLin
