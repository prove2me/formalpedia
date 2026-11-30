-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.StdSmoothChart.der_eq_dirDeriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:46:55.462955+00:00
-- url     : https://prove2.me/submissions/8c29b0d1-565d-49a9-8a18-9616107e2208

import Mathlib
import Definitions.hex_a7.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OneLeftSpMap
import Definitions.hex_ac.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ImplicitFunctionHolomorphicStatement
import Definitions.hex_8e.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AnChart
import Definitions.hex_fa.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationDeterminesChart
import Theorems.hex_e2.hex_ea.Thm_GlobalTheory_CompanionTheory_Ar_StdSmoothChart_dirDeriv_C
import Theorems.hex_0a.hex_d2.Thm_GlobalTheory_CompanionTheory_Ar_StdSmoothChart_dirDeriv_add
import Theorems.hex_76.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_StdSmoothChart_dirDeriv_mul
import Theorems.hex_03.hex_e9.Thm_GlobalTheory_CompanionTheory_Ar_StdSmoothChart_dirDeriv_X
import Theorems.hex_7b.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_StdSmoothChart_algebraMap_ring_eq
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.StdSmoothChart
open MvPolynomial
variable {R A ι σ : Type} [CommRing R] [CommRing A] [Algebra R A] [Fintype σ]
namespace GlobalTheory.CompanionTheory.Ar.StdSmoothChart
theorem _root_.solution [Fintype ι] (P : Algebra.SubmersivePresentation R A ι σ) (χ : A →+* ℂ)
    (D : A →+ ℂ) (h0 : ∀ r, D (algebraMap R A r) = 0)
    (hL : ∀ x y, D (x * y) = χ x * D y + χ y * D x) (p : MvPolynomial ι R) :
    D (algebraMap P.Ring A p) =
      dirDeriv (χ.comp (algebraMap R A)) (fun i => χ (P.val i)) (fun i => D (P.val i)) p := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [dirDeriv_C, show algebraMap P.Ring A (C a) = algebraMap R A a from
      (IsScalarTower.algebraMap_apply R P.Ring A a).symm]
    exact h0 a
  | add p q hp hq => rw [map_add, map_add, hp, hq, dirDeriv_add]
  | mul_X p i hp =>
    have hX : algebraMap P.Ring A (X i) = P.val i := by simp
    rw [map_mul, hL, dirDeriv_mul, dirDeriv_X, hX, hp, algebraMap_ring_eq]
    simp
end GlobalTheory.CompanionTheory.Ar.StdSmoothChart
