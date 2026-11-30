-- Prove2me | solution 1 for Auto.aux_thetaTildeFourier_bounds_on_annulus
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:19:20.47868+00:00
-- url     : https://prove2.me/submissions/0d5baad4-3f43-45f9-99f3-b6b15f7131b0

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_b5.hex_15.Thm_Auto_aux_phiThreeBC_C_deriv_bound
public import Theorems.hex_9e.hex_1d.Thm_Auto_aux_thetaTilde_linearComplex_norm_le_eight
public import Theorems.hex_47.hex_78.Thm_Auto_aux_thetaTilde_linearComplex_mul_norm_ge_one
public import Theorems.hex_79.hex_75.Thm_Auto_aux_thetaTildeFourier_deriv_zero
public import Theorems.hex_ba.hex_d6.Thm_Auto_aux_thetaTildeFourier_deriv_one
public import Theorems.hex_5f.hex_3f.Thm_Auto_aux_thetaTildeFourier_deriv_two
public import Theorems.hex_b3.hex_ea.Thm_Auto_aux_thetaTildeFourier_deriv_three

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    (b : windowBasedBumpFunctions) (xi : ℝ) (hxi : xi ∈ aux_frequencyAnnulus) :
    ‖iteratedDeriv 0 (aux_thetaTildeFourier b) xi‖ ≤ 2 * C_uniPair ∧
    ‖iteratedDeriv 1 (aux_thetaTildeFourier b) xi‖ ≤ 19 * C_uniPair ∧
    ‖iteratedDeriv 2 (aux_thetaTildeFourier b) xi‖ ≤ 309 * C_uniPair ∧
    ‖iteratedDeriv 3 (aux_thetaTildeFourier b) xi‖ ≤ 7425 * C_uniPair := by
  let H : ℝ → ℂ := aux_thetaTildeFourier b
  let a : ℂ := 2 * Real.pi * Complex.I
  let q : ℂ := a * (xi : ℂ)
  have hq : 1 ≤ ‖q‖ := by
    dsimp [q, a]
    exact aux_thetaTilde_linearComplex_mul_norm_ge_one hxi
  have ha : ‖a‖ ≤ 8 := by
    dsimp [a]
    exact aux_thetaTilde_linearComplex_norm_le_eight
  have hC0 : ‖iteratedDeriv 0 (aux_phiThreeBC.C b) xi‖ ≤ 2 * C_uniPair := by
    calc
      ‖iteratedDeriv 0 (aux_phiThreeBC.C b) xi‖ ≤
          (1 + (2 : ℝ) ^ 0) * C_uniPair :=
        aux_phiThreeBC.C_deriv_bound b 0 (by norm_num) xi
      _ = 2 * C_uniPair := by norm_num
  have hC1 : ‖iteratedDeriv 1 (aux_phiThreeBC.C b) xi‖ ≤ 3 * C_uniPair := by
    calc
      ‖iteratedDeriv 1 (aux_phiThreeBC.C b) xi‖ ≤
          (1 + (2 : ℝ) ^ 1) * C_uniPair :=
        aux_phiThreeBC.C_deriv_bound b 1 (by norm_num) xi
      _ = 3 * C_uniPair := by norm_num
  have hC2 : ‖iteratedDeriv 2 (aux_phiThreeBC.C b) xi‖ ≤ 5 * C_uniPair := by
    calc
      ‖iteratedDeriv 2 (aux_phiThreeBC.C b) xi‖ ≤
          (1 + (2 : ℝ) ^ 2) * C_uniPair :=
        aux_phiThreeBC.C_deriv_bound b 2 (by norm_num) xi
      _ = 5 * C_uniPair := by norm_num
  have hC3 : ‖iteratedDeriv 3 (aux_phiThreeBC.C b) xi‖ ≤ 9 * C_uniPair := by
    calc
      ‖iteratedDeriv 3 (aux_phiThreeBC.C b) xi‖ ≤
          (1 + (2 : ℝ) ^ 3) * C_uniPair :=
        aux_phiThreeBC.C_deriv_bound b 3 (by norm_num) xi
      _ = 9 * C_uniPair := by norm_num
  have h0eq := aux_thetaTildeFourier_deriv_zero b xi
  have h1eq := aux_thetaTildeFourier_deriv_one b xi
  have h2eq := aux_thetaTildeFourier_deriv_two b xi
  have h3eq := aux_thetaTildeFourier_deriv_three b xi
  have h0eq' : iteratedDeriv 0 (aux_phiThreeBC.C b) xi = q * H xi := by
    exact h0eq
  have h1eq' : iteratedDeriv 1 (aux_phiThreeBC.C b) xi =
      a * H xi + q * iteratedDeriv 1 H xi := by
    exact h1eq
  have h2eq' : iteratedDeriv 2 (aux_phiThreeBC.C b) xi =
      2 * a * iteratedDeriv 1 H xi + q * iteratedDeriv 2 H xi := by
    exact h2eq
  have h3eq' : iteratedDeriv 3 (aux_phiThreeBC.C b) xi =
      3 * a * iteratedDeriv 2 H xi + q * iteratedDeriv 3 H xi := by
    exact h3eq
  change ‖iteratedDeriv 0 H xi‖ ≤ _ ∧ ‖iteratedDeriv 1 H xi‖ ≤ _ ∧
    ‖iteratedDeriv 2 H xi‖ ≤ _ ∧ ‖iteratedDeriv 3 H xi‖ ≤ _
  have h0 : ‖iteratedDeriv 0 H xi‖ ≤ 2 * C_uniPair := by
    change ‖H xi‖ ≤ _
    calc
      ‖H xi‖ = 1 * ‖H xi‖ := by ring
      _ ≤ ‖q‖ * ‖H xi‖ := mul_le_mul_of_nonneg_right hq (norm_nonneg _)
      _ = ‖q * H xi‖ := (norm_mul q _).symm
      _ = ‖iteratedDeriv 0 (aux_phiThreeBC.C b) xi‖ := by
        rw [h0eq']
      _ ≤ 2 * C_uniPair := hC0
  have h0' : ‖H xi‖ ≤ 2 * C_uniPair := by
    simpa only [iteratedDeriv_zero] using h0
  have h1 : ‖iteratedDeriv 1 H xi‖ ≤ 19 * C_uniPair := by
    have hsolve : q * iteratedDeriv 1 H xi =
        iteratedDeriv 1 (aux_phiThreeBC.C b) xi - a * H xi := by
      rw [h1eq']
      ring
    calc
      ‖iteratedDeriv 1 H xi‖ = 1 * ‖iteratedDeriv 1 H xi‖ := by ring
      _ ≤ ‖q‖ * ‖iteratedDeriv 1 H xi‖ :=
        mul_le_mul_of_nonneg_right hq (norm_nonneg _)
      _ = ‖q * iteratedDeriv 1 H xi‖ := (norm_mul q _).symm
      _ = ‖iteratedDeriv 1 (aux_phiThreeBC.C b) xi - a * H xi‖ := by rw [hsolve]
      _ ≤ ‖iteratedDeriv 1 (aux_phiThreeBC.C b) xi‖ + ‖a * H xi‖ :=
        norm_sub_le _ _
      _ = ‖iteratedDeriv 1 (aux_phiThreeBC.C b) xi‖ + ‖a‖ * ‖H xi‖ := by
        rw [norm_mul]
      _ ≤ 3 * C_uniPair + 8 * (2 * C_uniPair) := by
        gcongr
      _ = 19 * C_uniPair := by ring
  have h1' : ‖iteratedDeriv 1 H xi‖ ≤ 19 * C_uniPair := h1
  have h2 : ‖iteratedDeriv 2 H xi‖ ≤ 309 * C_uniPair := by
    have hsolve : q * iteratedDeriv 2 H xi =
        iteratedDeriv 2 (aux_phiThreeBC.C b) xi -
          2 * a * iteratedDeriv 1 H xi := by
      rw [h2eq']
      ring
    calc
      ‖iteratedDeriv 2 H xi‖ = 1 * ‖iteratedDeriv 2 H xi‖ := by ring
      _ ≤ ‖q‖ * ‖iteratedDeriv 2 H xi‖ :=
        mul_le_mul_of_nonneg_right hq (norm_nonneg _)
      _ = ‖q * iteratedDeriv 2 H xi‖ := (norm_mul q _).symm
      _ = ‖iteratedDeriv 2 (aux_phiThreeBC.C b) xi -
          2 * a * iteratedDeriv 1 H xi‖ := by rw [hsolve]
      _ ≤ ‖iteratedDeriv 2 (aux_phiThreeBC.C b) xi‖ +
          ‖2 * a * iteratedDeriv 1 H xi‖ := norm_sub_le _ _
      _ = ‖iteratedDeriv 2 (aux_phiThreeBC.C b) xi‖ +
          2 * ‖a‖ * ‖iteratedDeriv 1 H xi‖ := by
        rw [norm_mul, norm_mul]
        norm_num
      _ ≤ 5 * C_uniPair + 2 * 8 * (19 * C_uniPair) := by
        gcongr
      _ = 309 * C_uniPair := by ring
  have h2' : ‖iteratedDeriv 2 H xi‖ ≤ 309 * C_uniPair := h2
  have h3 : ‖iteratedDeriv 3 H xi‖ ≤ 7425 * C_uniPair := by
    have hsolve : q * iteratedDeriv 3 H xi =
        iteratedDeriv 3 (aux_phiThreeBC.C b) xi -
          3 * a * iteratedDeriv 2 H xi := by
      rw [h3eq']
      ring
    calc
      ‖iteratedDeriv 3 H xi‖ = 1 * ‖iteratedDeriv 3 H xi‖ := by ring
      _ ≤ ‖q‖ * ‖iteratedDeriv 3 H xi‖ :=
        mul_le_mul_of_nonneg_right hq (norm_nonneg _)
      _ = ‖q * iteratedDeriv 3 H xi‖ := (norm_mul q _).symm
      _ = ‖iteratedDeriv 3 (aux_phiThreeBC.C b) xi -
          3 * a * iteratedDeriv 2 H xi‖ := by rw [hsolve]
      _ ≤ ‖iteratedDeriv 3 (aux_phiThreeBC.C b) xi‖ +
          ‖3 * a * iteratedDeriv 2 H xi‖ := norm_sub_le _ _
      _ = ‖iteratedDeriv 3 (aux_phiThreeBC.C b) xi‖ +
          3 * ‖a‖ * ‖iteratedDeriv 2 H xi‖ := by
        rw [norm_mul, norm_mul]
        norm_num
      _ ≤ 9 * C_uniPair + 3 * 8 * (309 * C_uniPair) := by
        gcongr
      _ = 7425 * C_uniPair := by ring
  exact ⟨h0, h1, h2, h3⟩
end Auto
