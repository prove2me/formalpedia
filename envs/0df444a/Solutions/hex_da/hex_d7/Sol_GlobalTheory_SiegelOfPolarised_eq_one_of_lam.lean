-- Prove2me | solution 1 for GlobalTheory.SiegelOfPolarised.eq_one_of_lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T07:06:02.441845+00:00
-- url     : https://prove2.me/submissions/c87e891c-a9fa-4a6d-a232-3f4434ea1a4c

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_08.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenMovePow
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_e9.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_KTrivExternalTensorPowerLineBundle
import Definitions.hex_48.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSiegPreOfPolAV
import Theorems.hex_00.hex_9e.Thm_GlobalTheory_SiegelOfPolarised_prod_lam
import Theorems.hex_f8.hex_93.Thm_GlobalTheory_BoxKernel_locGen_base
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_a3.hex_b5.Thm_GlobalTheory_KerPow_eq_one_of_locGen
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
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.SiegelOfPolarised
open PrimNorm
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A] {L : LB A.left}
namespace GlobalTheory.SiegelOfPolarised
theorem _root_.solution (hL : L.IsLB) (hK : Out.KTriv A L) {T : Over S} (x : T ⟶ A)
    (h : ∃ t : ((abelian₂ A L).pull (lift (snd A T ≫ x) (fst A T)).left).Gen, t.IsGen) : x = 1 := by
  have H := ((KerPow.pull_iff _ _ _).1 h).pull (β_ T A).hom.left
    (φ' := fun I : ULift.{0} (Finset (Fin 2)) => (lift (fst T A ≫ x) (snd T A)).left ≫ (psum A (x2 A) I.down).left)
    (fun I => by
      rw [← Category.assoc, ← Over.comp_left, comp_lift, braiding_hom_snd_assoc, braiding_hom_fst])
  have H₁ : KerPow.LocGen L (fst T A).left
      (fun I : ULift.{0} (Finset (Fin 2)) => (lift (fst T A ≫ x) (snd T A)).left ≫ (psum A (x2 A) I.down).left)
      (fun I => (-1) ^ (2 - I.down.card)) := fun p => ⟨⊤, trivial, H.pull _ fun _ => rfl⟩
  have H₂ := BoxKernel.locGen_base hL (fst T A).left (K := Fin 2) ![(1 : T ⟶ A).left, x.left] ![1, -1]
  refine KerPow.eq_one_of_locGen hK x (H₁.comb hL H₂ fun U _ g => ?_)
  rw [prod_lam, Fin.prod_univ_two, Fin.prod_univ_two]
  show _ * (g (fst T A ≫ (1 : T ⟶ A)).left ^ (1 : ℤ) * g (fst T A ≫ x).left ^ (-1 : ℤ))⁻¹ =
    g ((fst T A ≫ x) * snd T A).left ^ (1 : ℤ) * g (snd T A).left ^ (-1 : ℤ)
  rw [MonObj.comp_one, diff₂]
  apply Additive.ofMul.injective
  simp only [zpow_neg, zpow_one, ofMul_mul, ofMul_inv]
  abel
end GlobalTheory.SiegelOfPolarised
