-- Prove2me | solution 1 for GlobalTheory.PrimNormPol.normCls_transl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:43:28.211369+00:00
-- url     : https://prove2.me/submissions/7d0f9657-adf2-4810-952d-bff616c1a2ac

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfMemChart
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_ee.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NormalisedPolarisation
import Theorems.hex_57.hex_23.Thm_GlobalTheory_PrimNormPol_nested_of_hasGen
import Theorems.hex_22.hex_46.Thm_GlobalTheory_KerPow_HasGen_of_range
import Theorems.hex_52.hex_52.Thm_GlobalTheory_KerPow_pull_iff
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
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
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.PrimNormPol
open GlobalTheory.MulPull GlobalTheory.PrimNorm
variable {S : Scheme.{0}} {B : Over S} [GrpObj B] [IsCommMonObj B] {L : LB B.left}
namespace GlobalTheory.PrimNormPol
theorem _root_.solution (hL : L.IsLB) (w : B ⟶ B) {T : Over S} (x : T ⟶ B) (V : T.left.Opens)
    (c : ∃ c : LB.Gen ((Out.translDiff B (cubeLB B ![𝟙 B, w] L) x).pull ((fst T B).left ⁻¹ᵁ V).ι), c.IsGen)
    {Z : Over S} (u : Z ⟶ T) (b : Z ⟶ B) (hu : ∀ z, u.left z ∈ V) :
    normCls L w ((u ≫ x) * b).left = normCls L w b.left := by
  obtain ⟨t, ht⟩ := c
  have hV : GlobalTheory.KerPow.HasGen (cubeLB B ![𝟙 B, w] L)
      (fun k => ((fst T B).left ⁻¹ᵁ V).ι ≫
        ![(lift (fst T B ≫ x) (snd T B) ≫ μ).left, (snd T B).left] k) ![1, -1] :=
    (GlobalTheory.KerPow.pull_iff _ _ _).1 ⟨t, ht⟩
  have hρ : ∀ z, (lift u b).left z ∈ (fst T B).left ⁻¹ᵁ V := fun z => by
    have hz := hu z
    rw [← lift_fst u b, Over.comp_left] at hz
    exact hz
  have hZ := GlobalTheory.KerPow.HasGen.of_range hV (lift u b).left hρ
    (φ' := ![((u ≫ x) * b).left, b.left]) (fun k => by
      fin_cases k
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, ← Over.comp_left, Hom.mul_def]
        rw [← Category.assoc, comp_lift, ← Category.assoc, lift_fst, lift_snd]
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← Over.comp_left,
          lift_snd])
  have hn : ∏ k : Fin 2, normCls L w (![((u ≫ x) * b).left, b.left] k) ^ (![1, -1] : Fin 2 → ℤ) k = 1 :=
    nested_of_hasGen hL _ _ _ _ hZ
  simp only [Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, zpow_one, zpow_neg] at hn
  exact mul_inv_eq_one.mp hn
end GlobalTheory.PrimNormPol
