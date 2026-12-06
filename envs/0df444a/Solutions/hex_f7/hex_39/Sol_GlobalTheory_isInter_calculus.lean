-- Prove2me | solution 1 for GlobalTheory.isInter_calculus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:26:10.5841+00:00
-- url     : https://prove2.me/submissions/435997a3-dbf8-4a3d-8f07-f1a52f207680

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_7c.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometricCombUnitOne
import Theorems.hex_84.hex_f3.Thm_GlobalTheory_HermLB_isInter_of_comb
import Theorems.hex_05.hex_64.Thm_GlobalTheory_HermLB_lin_add_int
import Theorems.hex_e3.hex_2f.Thm_GlobalTheory_ArInt_isometric_comb_add
import Theorems.hex_3a.hex_2b.Thm_GlobalTheory_ArInt_isometric_comb_single
import Theorems.hex_1c.hex_e5.Thm_GlobalTheory_ArInt_lin_single
import Theorems.hex_50.hex_ce.Thm_GlobalTheory_Cartier_IsDivOfForm_unique
import Theorems.hex_cd.hex_b8.Thm_GlobalTheory_Cartier_Presents_unique
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_6b.hex_ad.Thm_GlobalTheory_HermLB_IsArithHeight_unique
import Theorems.hex_ad.hex_fb.Thm_GlobalTheory_HermLB_IsInter_unique
import Theorems.hex_6c.hex_90.Thm_GlobalTheory_HermLB_IsSelfInter_unique
import Theorems.hex_f9.hex_77.Thm_GlobalTheory_HermLB_Isometric_isSelfInter
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_e0.hex_16.Thm_GlobalTheory_PPAS_IsCh2Omega_unique
import Theorems.hex_9b.hex_be.Thm_GlobalTheory_PPAS_IsDualRiemann_unique
import Theorems.hex_8b.hex_96.Thm_GlobalTheory_Published_ArCalc_arExists
import Theorems.hex_57.hex_1a.Thm_GlobalTheory_Published_ArCalc_arIso
import Theorems.hex_b3.hex_5d.Thm_GlobalTheory_Published_ArCalc_arMix
import Theorems.hex_9e.hex_c5.Thm_GlobalTheory_TorusUnit_IsCharNear_unique
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_5a.hex_72.Thm_GlobalTheory_VB_IsMaxSubDeg_unique
import Theorems.hex_65.hex_e3.Thm_GlobalTheory_VMetric_IsCh2Deg_unique
import Theorems.hex_8e.hex_52.Thm_GlobalTheory_VMetric_IsFlagCh2_unique
import Theorems.hex_f5.hex_84.Thm_GlobalTheory_WeierstrassCurve_IsAddLawHom_unique
import Theorems.hex_71.hex_0b.Thm_GlobalTheory_Weight_IsConj_tens
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open GlobalTheory.ArInt GlobalTheory.Cartier
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : GlobalTheory.Published.ArCalc → ∀ (k : Type) [CommRing k] (X : Scheme.{0}) (p : X ⟶ Sp k) [IsIntegral X]
    [IsLocallyNoetherian X], IsArithVar p 1 → ∀ (L L' M : HermLB p), (∃ a, L.IsInter M a) ∧
      (∀ a, L.IsInter M a → M.IsInter L a) ∧
      (∀ a a', L.IsInter M a → L'.IsInter M a' → (L.tens L').IsInter M (a + a')) ∧
      ∀ a x y z, L.IsInter M a → L.IsSelfInter x → M.IsSelfInter y → (L.tens M).IsSelfInter z →
        z = x + 2 * a + y := by
  intro hC k _ X p _ _ hX L L' M
  have HE := hC.arExists
  have HM := hC.arMix
  have HI := hC.arIso
  let T : Fin 3 → HermLB p := ![L, L', M]
  obtain ⟨Ψ, hΨ⟩ := ((HE k X p 1 hX).2 (Fin 3) T).1
  let e : Fin 3 → Fin 3 → ℤ := fun i => Pi.single i 1
  have c₀ : (comb T (e 0)).Isometric L := isometric_comb_single T 0
  have c₁ : (comb T (e 1)).Isometric L' := isometric_comb_single T 1
  have c₂ : (comb T (e 2)).Isometric M := isometric_comb_single T 2
  have l (i : Fin 3) : (lin fun j => ((e i j : ℤ) : ℝ)) = MvPolynomial.X i := lin_single i
  have s₀₁ : (comb T (e 0 + e 1)).Isometric (L.tens L') :=
    (isometric_comb_add T _ _).trans (c₀.tens c₁)
  have s₀₂ : (comb T (e 0 + e 2)).Isometric (L.tens M) :=
    (isometric_comb_add T _ _).trans (c₀.tens c₂)
  have I₀ := HermLB.isInter_of_comb HE HM HI hX hΨ c₀ c₂
  have I₀' := HermLB.isInter_of_comb HE HM HI hX hΨ c₂ c₀
  have I₁ := HermLB.isInter_of_comb HE HM HI hX hΨ c₁ c₂
  have I₀₁ := HermLB.isInter_of_comb HE HM HI hX hΨ s₀₁ c₂
  rw [l, l] at I₀ I₀' I₁
  rw [HermLB.lin_add_int, l, l, l] at I₀₁
  refine ⟨⟨_, I₀⟩, fun a ha => ?_, fun a a' ha ha' => ?_, fun a x y z ha hx hy hz => ?_⟩
  · rw [ha.unique hX I₀, mul_comm]
    exact I₀'
  · rw [ha.unique hX I₀, ha'.unique hX I₁, ← map_add, ← add_mul]
    exact I₀₁
  · have S₀ := c₀.isSelfInter hX (hΨ.1 (e 0))
    have S₂ := c₂.isSelfInter hX (hΨ.1 (e 2))
    have S := s₀₂.isSelfInter hX (hΨ.1 (e 0 + e 2))
    rw [l] at S₀ S₂
    rw [HermLB.lin_add_int, l, l] at S
    rw [hx.unique hX S₀, hy.unique hX S₂, hz.unique hX S, ha.unique hX I₀]
    have E : (MvPolynomial.X 0 + MvPolynomial.X 2 : MvPolynomial (Fin 3) ℝ) ^ (1 + 1) =
        MvPolynomial.X 0 ^ (1 + 1) + (MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 0 * MvPolynomial.X 2) +
          MvPolynomial.X 2 ^ (1 + 1) := by ring
    rw [E, map_add, map_add, map_add]
    ring
end GlobalTheory
