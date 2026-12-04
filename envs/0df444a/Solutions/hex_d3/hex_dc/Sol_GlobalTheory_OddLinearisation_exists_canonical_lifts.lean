-- Prove2me | solution 1 for GlobalTheory.OddLinearisation.exists_canonical_lifts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:07:11.282663+00:00
-- url     : https://prove2.me/submissions/53763a64-4cf0-4f81-a971-5f9f058f3139

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SymmetricLiftOddOrderExistsUnique
import Definitions.hex_bd.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LbPowDescendsOfIsotropic
import Definitions.hex_30.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SeesawRigidifiedLineBundleDenseFibresStatement
import Definitions.hex_c1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymAndLinearisationOdd
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_32.hex_78.Thm_GlobalTheory_ThetaSplit_exists_gen_lbPow
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_8d.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_up
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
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
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.OddLinearisation
open KerPow ThetaSplit
namespace GlobalTheory.OddLinearisation
theorem _root_.solution {X Y : Scheme.{0}} {L : LB X} {M : LB Y} (hL : L.IsLB) (hM : M.IsLB) {φ : X ⟶ Y}
    {n : ℕ} (hw : LBIso (lbPow L n) (M.pull φ)) {μ' : X ⟶ X} {k : ℤ} (hk : k = n)
    (α : LB.Gen (LB.LinComb L (K := Fin 2) ![𝟙 X, μ'] ![k, -1])) (hα : α.IsGen) :
    ∃ B : ∀ (Z : Scheme.{0}) (z : Z), ((Z ⟶ Y) → M.ι) → (Z ⟶ X) → (Z.presheaf.stalk z)ˣ,
      ∀ t : X ⟶ X, t ≫ μ' = μ' → ∃ g : LB.Gen (LB.LinComb M (K := Fin 2) (fun i => ![𝟙 X, t] i ≫ φ) ![1, -1]),
        g.IsGen ∧ ∀ (Z : Scheme.{0}) (r : Z ⟶ X) (z : Z) (J), Good M z J →
          val g r z J = B Z z J r * (B Z z J (r ≫ t))⁻¹ := by
  subst hk
  obtain ⟨w, hw⟩ := hw
  have hP : (lbPow L n).IsLB := DVR.linComb_isLB L hL _ _
  choose I hI using fun (Z : Scheme.{0}) (z : Z) (χ : Z ⟶ X) => exists_chart hP (χ z)
  refine ⟨fun Z z J r => gw w r z (J (r ≫ φ)) (I Z z r) * val α r z (fun χ => I Z z χ PUnit.unit), fun t ht => ?_⟩
  obtain ⟨a, ha, va⟩ := exists_gen hL (K' := Fin 2) (φ' := ![𝟙 X, t]) (ε' := ![(n : ℤ), -(n : ℤ)]) (fun U _ h => by
      simp only [Fintype.prod_sum_type, Fin.prod_univ_two, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        Matrix.cons_val_one, Category.comp_id, ht]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_zpow]
      module)
    (LB.mulGen L _ _ _ _ α (LB.invGen L _ _ (LB.pullGen L _ _ α t)))
    (DVR.mulGen_isGen _ _ _ _ _ _ _ hα (DVR.invGen_isGen _ _ _ _ (DVR.pullGen_isGen _ _ _ _ hα _)))
  obtain ⟨b, hb, vb⟩ := exists_gen_lbPow n (ε := ![1, -1]) (fun k => by fin_cases k <;> simp) a ha 1
  obtain ⟨g, hg, vg⟩ := exists_up ((isGen_iff w).1 hw) hM hP b hb
  refine ⟨g, hg, fun Z r z J hJ => ?_⟩
  have hI' : Good (lbPow L n) z (I Z z) := hI Z z
  have hI'' : Good L z (fun χ => I Z z χ PUnit.unit) := fun χ => Set.mem_iInter.1 (hI' χ) PUnit.unit
  refine (vg Z r z _ _ (hJ.mem _ r) (hI'.mem _ r)).trans ?_
  have e := vb Z r z _ hI'
  rw [va Z r z _ hI'', val_mul hI'', val_inv, val_pull hI'', map_one, _root_.mul_one] at e
  refine (congrArg (_ * ·) e).trans ?_
  rw [pw, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Category.comp_id, Category.id_comp, Category.assoc,
    zpow_one, zpow_neg, mul_inv]
  ac_rfl
end GlobalTheory.OddLinearisation
