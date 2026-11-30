-- Prove2me | solution 1 for GlobalTheory.FrameSign.prod_factor_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:10:16.237824+00:00
-- url     : https://prove2.me/submissions/4505bc5c-ce0c-4c1c-99bb-e7b60f4f2d73

import Mathlib
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_55.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_IsOrth
import Definitions.hex_78.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_TripleProductTorusPeriodicBounded
import Definitions.hex_62.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_AhFrameFactorEqNegOnePowRiemannForm
import Theorems.hex_78.hex_6f.Thm_GlobalTheory_AppellHumbertTrivial_continuous_hermForm_self
import Theorems.hex_5f.hex_e7.Thm_GlobalTheory_AppellHumbertTrivial_hermForm_add_left
import Theorems.hex_bb.hex_8e.Thm_GlobalTheory_AppellHumbertTrivial_hermForm_smul_left
import Theorems.hex_93.hex_fd.Thm_GlobalTheory_AppellHumbertTrivial_hermForm_swap
import Theorems.hex_99.hex_a6.Thm_GlobalTheory_FrameUnits_differentiableOn_fun_prod
import Theorems.hex_2b.hex_c4.Thm_GlobalTheory_FrameUnits_form_eq_zero_and_const
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_17.hex_4b.Thm_GlobalTheory_PullHermitian_exists_glue
import Theorems.hex_cf.hex_49.Thm_GlobalTheory_SelfCube_exists_glue
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree GlobalTheory.EtaForm GlobalTheory.EtaAn GlobalTheory.ArcQ
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.FrameSign
open GlobalTheory.AppellHumbertTrivial GlobalTheory.FrameUnits GlobalTheory.CubeValues
namespace GlobalTheory.FrameSign
theorem _root_.solution {g : ℕ} {Ix K : Type} [Fintype K] {S : Set (Fin g → ℂ)} {R : ℝ}
    (hS : ∀ z, ∃ l ∈ S, ‖z + l‖ ≤ R) {Hm : Matrix (Fin g) (Fin g) ℂ} (hH : Hm.IsHermitian)
    (χ : (Fin g → ℂ) → ℂ) (W : Ix → Set (Fin g → ℂ)) (hWo : ∀ j, IsOpen (W j)) (hWc : ∀ z, ∃ j, z ∈ W j)
    (hWp : ∀ l ∈ S, ∀ j z, z ∈ W j → z + l ∈ W j)
    (fr : Ix → (Fin g → ℂ) → ℂ) (c : Ix → Ix → (Fin g → ℂ) → ℂ)
    (hd : ∀ j, DifferentiableOn ℂ (fr j) (W j)) (hne : ∀ j z, z ∈ W j → fr j z ≠ 0)
    (hc : ∀ j j' z, z ∈ W j → z ∈ W j' → fr j z = c j j' z * fr j' z)
    (hχ : ∀ l ∈ S, ‖χ l‖ = 1)
    (hf : ∀ l ∈ S, ∀ j z, z ∈ W j → fr j z = χ l * Complex.exp (Real.pi * hermForm Hm z l +
      Real.pi / 2 * hermForm Hm l l) * fr j (z + l))
    (ε : K → ℤ) (lam : K → (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)) (hΛ : ∀ l ∈ S, ∀ k, lam k l ∈ S)
    (T : (K → Ix) → (Fin g → ℂ) → ℂ)
    (hTd : ∀ j, DifferentiableOn ℂ (T j) {z | ∀ k, lam k z ∈ W (j k)})
    (hT0 : ∀ j z, (∀ k, lam k z ∈ W (j k)) → T j z ≠ 0)
    (hTc : ∀ j j' z, (∀ k, lam k z ∈ W (j k)) → (∀ k, lam k z ∈ W (j' k)) →
      T j z = (∏ k, c (j k) (j' k) (lam k z) ^ ε k) * T j' z)
    (hTp : ∀ l ∈ S, ∀ j z, T j (z + l) = T j z) :
    ∀ l ∈ S, ∏ k, χ (lam k l) ^ ε k = 1 := by
  have hld : ∀ k, Differentiable ℂ (lam k) := fun k =>
    (LinearMap.toContinuousLinearMap (lam k)).differentiable
  let D : (K → Ix) → Set (Fin g → ℂ) := fun j => {z | ∀ k, lam k z ∈ W (j k)}
  have hDo : ∀ j, IsOpen (D j) := fun j => by
    simp only [D, Set.setOf_forall]
    exact isOpen_iInter_of_finite fun k => (hWo (j k)).preimage (hld k).continuous
  have hcov : ∀ z, ∃ j, z ∈ D j := fun z => by
    choose a ha using hWc
    exact ⟨fun k => a (lam k z), fun k => ha _⟩
  let F : (K → Ix) → (Fin g → ℂ) → ℂ := fun j z => ∏ k, fr (j k) (lam k z) ^ ε k
  have hF0 : ∀ j z, z ∈ D j → F j z ≠ 0 := fun j z hz =>
    Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (hne _ _ (hz k))
  obtain ⟨ψ, hψ, hG⟩ := PullHermitian.exists_glue D hDo hcov
    (fun j z => T j z * (F j z)⁻¹)
    (fun j => by
      have dF : DifferentiableOn ℂ (fun z => ∏ k, fr (j k) (lam k z) ^ ε k) (D j) :=
        differentiableOn_fun_prod _ fun k => DifferentiableOn.zpow
          ((hd (j k)).comp (hld k).differentiableOn fun z hz => hz k)
          (Or.inl fun z hz => hne _ _ (hz k))
      exact (hTd j).mul (dF.inv (hF0 j)))
    (fun j j' z hz hz' => by
      have e3 := hTc j j' z hz hz'
      have c1 : F j z = (∏ k, c (j k) (j' k) (lam k z) ^ ε k) * F j' z := by
        simp only [F]
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [hc _ _ _ (hz k) (hz' k), mul_zpow]
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff (hF0 _ _ hz) (hF0 _ _ hz'), e3, c1]
      ring)
  have hψ0 : ∀ z, ψ z ≠ 0 := fun z => by
    obtain ⟨j, hj⟩ := hcov z
    rw [hG j z hj]
    exact mul_ne_zero (hT0 j z hj) (inv_ne_zero (hF0 j z hj))
  have hper : ∀ l ∈ S, ∀ z, ψ (z + l) = (∏ k, χ (lam k l) ^ ε k) *
      Complex.exp (Real.pi * ∑ k, (ε k : ℂ) * hermForm Hm (lam k z) (lam k l) +
        Real.pi / 2 * ∑ k, (ε k : ℂ) * hermForm Hm (lam k l) (lam k l)) * ψ z := fun l hl z => by
    obtain ⟨j, hj⟩ := hcov z
    have hj' : z + l ∈ D j := fun k => by
      rw [map_add]
      exact hWp _ (hΛ l hl k) _ _ (hj k)
    have c1 : F j z = (∏ k, χ (lam k l) ^ ε k) *
        Complex.exp (Real.pi * ∑ k, (ε k : ℂ) * hermForm Hm (lam k z) (lam k l) +
          Real.pi / 2 * ∑ k, (ε k : ℂ) * hermForm Hm (lam k l) (lam k l)) * F j (z + l) := by
      simp only [F]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Complex.exp_sum,
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [hf _ (hΛ l hl k) (j k) (lam k z) (hj k), map_add, mul_zpow, mul_zpow,
        ← Complex.exp_int_mul]
      congr 3
      ring
    rw [hG j z hj, hG j _ hj', hTp l hl]
    have key : ∀ a b c d : ℂ, b ≠ 0 → c ≠ 0 → b = a * c → d * c⁻¹ = a * (d * b⁻¹) := by
      rintro a _ c d h1 h2 rfl
      have := left_ne_zero_of_mul h1
      field_simp
    exact key _ _ _ _ (hF0 j z hj) (hF0 j _ hj') c1
  obtain ⟨h1, h2⟩ := form_eq_zero_and_const hS ψ hψ hψ0
    (fun z w => ∑ k, (ε k : ℂ) * hermForm Hm (lam k z) (lam k w))
    (continuous_finset_sum _ fun k _ => continuous_const.mul
      ((continuous_hermForm_self Hm).comp (hld k).continuous))
    (fun z z' w => by simp only [map_add, hermForm_add_left, mul_add, Finset.sum_add_distrib])
    (fun c z w => by
      simp only [map_smul, hermForm_smul_left, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring)
    (fun z w => by
      simp only [star_sum, star_mul', star_intCast]
      exact Finset.sum_congr rfl fun k _ => by rw [hermForm_swap hH])
    (fun l hl => ⟨_, by simp [norm_prod, norm_zpow, hχ _ (hΛ l hl _)], hper l hl⟩)
  intro l hl
  have := hper l hl 0
  rw [h1, h1, h2, mul_zero, mul_zero, add_zero, Complex.exp_zero, _root_.mul_one] at this
  exact (mul_eq_right₀ (hψ0 0)).1 this.symm
end GlobalTheory.FrameSign
