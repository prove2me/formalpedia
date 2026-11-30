-- Prove2me | solution 1 for GlobalTheory.TensorAmple.exists_leftInverse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:30:24.165004+00:00
-- url     : https://prove2.me/submissions/a9052321-f87f-4474-a09d-9ab6afc037cd

import Mathlib
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_7c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLbHermitian
import Definitions.hex_03.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_TensorMapFiniteOfSplitStatement
import Definitions.hex_91.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleExternalTensorPowerGroupPower
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_a1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLeftInverse
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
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
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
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
open GlobalTheory GlobalTheory.Serre
open scoped CategoryTheory.Obj UpperHalfPlane TensorProduct
open GlobalTheory GlobalTheory.TensorAmple
open GlobalTheory.CechPic GlobalTheory.HermTensorLB
namespace GlobalTheory.TensorAmple
theorem _root_.solution {O : Type} [CommRing O] (bar : O →+* O) {M : Type} [AddCommGroup M] [Module O M]
    (h : M → M → O) (hadd : ∀ m m' n, h (m + m') n = h m n + h m' n)
    (hsmul : ∀ (c : O) m n, h (c • m) n = c * h m n) (hsym : ∀ m n, h n m = bar (h m n))
    (hperf : ∀ l : M →ₗ[O] O, ∃! n, ∀ m, l m = h m n) {n k : ℕ} (l : Fin k → (M →ₗ[O] O))
    (hl : ∀ m m', (n : O) * h m m' = ∑ i, l i m * bar (l i m')) :
    ∃ r : (Fin k → O) →ₗ[O] M, ∀ m, r (LinearMap.pi l m) = n • m := by
  choose e he using fun i => (hperf (l i)).exists
  let f : M → (M →ₗ[O] O) := fun y =>
    { toFun := fun x => h x y, map_add' := fun a b => hadd a b y, map_smul' := fun c a => hsmul c a y }
  refine ⟨Fintype.linearCombination O e, fun m => ?_⟩
  refine (hperf (f (n • m))).unique (fun x => ?_) (fun x => rfl)
  change h x (n • m) = h x _
  rw [hsym (n • m), hsym (Fintype.linearCombination O e _), Fintype.linearCombination_apply]
  change bar (f x (n • m)) = bar (f x _)
  rw [map_sum, map_nsmul, map_sum, map_nsmul]
  change n • bar (h m x) = ∑ i, bar (h (l i m • e i) x)
  simp only [hsmul, map_mul, ← hsym, ← he]
  rw [nsmul_eq_mul, hl]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _
end GlobalTheory.TensorAmple
