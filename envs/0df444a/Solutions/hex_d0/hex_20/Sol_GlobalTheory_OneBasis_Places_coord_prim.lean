-- Prove2me | solution 1 for GlobalTheory.OneBasis.Places.coord_prim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:08:36.394554+00:00
-- url     : https://prove2.me/submissions/4250f4c6-e035-497a-ac34-2440e5afbe96

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_3c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMatrixBasisAllPlacesTorsionDet
import Theorems.hex_93.hex_75.Thm_GlobalTheory_OneBasis_Places_coord_mem
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
open GlobalTheory GlobalTheory.OneBasis GlobalTheory.OneBasis.Places
namespace GlobalTheory.OneBasis.Places
theorem _root_.solution {F : Type} [Field F] (O : ValuationSubring F) {r : ℕ} {B : Matrix (Fin r) (Fin r) F} {p : Fin r → F}
    {s : Set (Fin r → F)} (hB : B.det ≠ 0) (hp : ∀ i, p i ≠ 0)
    (h : ∀ a : Fin r → F, (∀ i, a i / p i ∈ O) ↔ Matrix.vecMul a B ∈ Submodule.span O s) (a : Fin r → F)
    (ha : ∀ i, a i ∈ O) (ha1 : ∃ i, O.valuation (a i) = 1) :
    ∃ e ∈ s, O.valuation (a ⬝ᵥ fun j => Matrix.vecMul e B⁻¹ j / p j) = 1 := by
  classical
  by_contra hne
  push Not at hne
  have hall : ∀ x ∈ Submodule.span O s, O.valuation (a ⬝ᵥ fun j => Matrix.vecMul x B⁻¹ j / p j) < 1 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem e he =>
      refine lt_of_le_of_ne ?_ (hne e he)
      rw [O.valuation_le_one_iff]
      exact sum_mem fun j _ => mul_mem (ha j) (coord_mem O hB h he j)
    | zero => simp [dotProduct]
    | add x y _ _ hx hy =>
      have : (a ⬝ᵥ fun j => Matrix.vecMul (x + y) B⁻¹ j / p j) =
          (a ⬝ᵥ fun j => Matrix.vecMul x B⁻¹ j / p j) + (a ⬝ᵥ fun j => Matrix.vecMul y B⁻¹ j / p j) := by
        simp [dotProduct, Matrix.add_vecMul, add_div, mul_add, Finset.sum_add_distrib]
      rw [this]
      exact Valuation.map_add_lt _ hx hy
    | smul c x _ hx =>
      have : (a ⬝ᵥ fun j => Matrix.vecMul (c • x) B⁻¹ j / p j) =
          (c : F) * (a ⬝ᵥ fun j => Matrix.vecMul x B⁻¹ j / p j) := by
        have : c • x = (c : F) • x := rfl
        rw [this, Matrix.smul_vecMul]
        simp only [dotProduct, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [this, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (O.valuation_le_one c)) hx
  obtain ⟨i, hi⟩ := ha1
  have h1 := hall _ ((h (Pi.single i (p i))).1 fun j => by
    by_cases hj : j = i
    · subst hj; simp [hp j]
    · simp [hj])
  rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (Ne.isUnit hB), Matrix.vecMul_one] at h1
  have : (a ⬝ᵥ fun j => (Pi.single i (p i) : Fin r → F) j / p j) = a i := by
    rw [dotProduct, Finset.sum_eq_single i]
    · simp [hp i]
    · intro j _ hj; simp [hj]
    · simp
  rw [this, hi] at h1
  exact lt_irrefl _ h1
end GlobalTheory.OneBasis.Places
