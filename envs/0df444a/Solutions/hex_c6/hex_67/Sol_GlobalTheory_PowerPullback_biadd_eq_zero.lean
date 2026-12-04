-- Prove2me | solution 1 for GlobalTheory.PowerPullback.biadd_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:32:40.611133+00:00
-- url     : https://prove2.me/submissions/ed9c2625-fff0-4b2e-a005-9cbb2cceb43f

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoLinCombSymmBiadditiveSubstitution
import Definitions.hex_28.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BiadditiveOfTrivAxes
import Definitions.hex_d0.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIffEighthPowerPullback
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
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.PowerPullback
namespace GlobalTheory.PowerPullback
theorem _root_.solution {G M : Type*} [CommGroup G] [AddCommGroup M] (D : G → G → M)
    (hB : ∀ x x' y, D (x * x') y = D x y + D x' y) (hs : ∀ x y, D x y = D y x) {n : ℕ}
    (W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (hW : (W + W.transpose).det = 1)
    (h : ∀ x : Fin (n + 1) → G, ∑ uv : Fin (n + 1) × Fin (n + 1), W uv.1 uv.2 • D (x uv.1) (x uv.2) = 0)
    (a b : G) : D a b = 0 := by
  have h1 : ∀ y, D 1 y = 0 := fun y => by
    have e := hB 1 1 y
    rw [_root_.mul_one] at e
    exact add_left_cancel (a := D 1 y) (by rw [add_zero]; exact e.symm)
  have h2 : ∀ y, D y 1 = 0 := fun y => by rw [hs]; exact h1 y
  have hB' : ∀ x y y', D x (y * y') = D x y + D x y' := fun x y y' => by
    rw [hs, hB, hs y x, hs y' x]
  have hpol : ∀ y z : Fin (n + 1) → G,
      ∑ uv : Fin (n + 1) × Fin (n + 1), (W + W.transpose) uv.1 uv.2 • D (y uv.1) (z uv.2) = 0 := by
    intro y z
    have e := h (y * z)
    simp only [Pi.mul_apply, hB, hB', smul_add, Finset.sum_add_distrib, h y, h z] at e
    have hswap : ∑ uv : Fin (n + 1) × Fin (n + 1), W uv.2 uv.1 • D (y uv.1) (z uv.2) =
        ∑ uv : Fin (n + 1) × Fin (n + 1), W uv.1 uv.2 • D (z uv.1) (y uv.2) :=
      Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun uv => by rw [hs]; rfl)
    simp only [Matrix.add_apply, Matrix.transpose_apply, add_smul, Finset.sum_add_distrib, hswap]
    rw [← e]
    abel
  have hk : ∀ k, (W + W.transpose) k 0 • D a b = 0 := by
    intro k
    have e := hpol (Pi.mulSingle k a) (Pi.mulSingle 0 b)
    rwa [Finset.sum_eq_single (k, 0) ?_ (by simp), Pi.mulSingle_eq_same, Pi.mulSingle_eq_same] at e
    rintro ⟨u, v⟩ _ huv
    by_cases hu : u = k
    · subst hu
      have hv : v ≠ 0 := fun hv => huv (by rw [hv])
      simp [Pi.mulSingle_eq_of_ne hv, h2]
    · simp [Pi.mulSingle_eq_of_ne hu, h1]
  have hadj := congrFun (congrFun (Matrix.adjugate_mul (W + W.transpose)) 0) 0
  rw [hW, Matrix.mul_apply, one_smul, Matrix.one_apply_eq] at hadj
  calc D a b = (1 : ℤ) • D a b := (one_smul _ _).symm
    _ = (∑ k, (W + W.transpose).adjugate 0 k * (W + W.transpose) k 0) • D a b := by rw [hadj]
    _ = 0 := by
      rw [Finset.sum_smul]
      exact Finset.sum_eq_zero fun k _ => by rw [mul_smul, hk k, smul_zero]
end GlobalTheory.PowerPullback
