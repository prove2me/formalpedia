-- Prove2me | solution 1 for Auto.aux_whitneyM3_frequency_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:18:55.827146+00:00
-- url     : https://prove2.me/submissions/9123ad1f-dffc-48b2-b495-8e260df29d3d

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_dd.hex_1f.Thm_Auto_aux_windowRescale_integrable
public import Theorems.hex_33.hex_1e.Thm_Auto_aux_fourier_sub_of_integrable
public import Theorems.hex_e2.hex_35.Thm_Auto_aux_windowRescale_fourier
public import Theorems.hex_18.hex_d0.Thm_Auto_aux_windowRescale_fourier_zero_of_inv_lt_abs
public import Theorems.hex_9a.hex_ed.Thm_Auto_aux_planeRescale_memW0
public import Theorems.hex_28.hex_a2.Thm_Auto_aux_planeRescale_planeFourier
public import Theorems.hex_c8.hex_89.Thm_Auto_aux_whitneyM3_planeFourier_formula
public import Theorems.hex_ef.hex_87.Thm_Auto_aux_whitney_windowRescale_zero_of_upper_support
public import Theorems.hex_e6.hex_0f.Thm_Auto_aux_whitney_planeRescale_zero_of_coordinate_upper_support
public import Theorems.hex_e5.hex_78.Thm_Auto_aux_whitneyM3_support_of_formula_and_kills
public import Theorems.hex_93.hex_6d.Thm_Auto_aux_memW0_sub


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (a : ℤ → ℝ) (ha : SpacedSequence a)
    (hgap : ∀ j : ℤ, (2 : ℝ) ^ 11 * a (j - 1) ≤ a j)
    (phi0 phi1 psi : SchwartzMap ℝ ℝ) (hpair : uniPair phi0 phi1)
    (Psi : WhitneyKernelData)
    (hpsi : Function.support
      (FourierTransform.fourier (fun x : ℝ => (psi x : ℂ))) ⊆
        aux_annulusOne 1 ((2 : ℝ) ^ 6))
    (j : ℤ) :
    Function.support (aux_planeFourier (fun v =>
      aux_planeRescale (a j) Psi.kernel v -
        (2 * tensorSquare (fun x =>
            aux_windowRescale phi0 ((2 : ℝ) ^ (-5 : ℤ) * a j) x -
              aux_windowRescale phi1 ((2 : ℝ) ^ (5 : ℤ) * a j) x) v -
          tensorSquare (aux_windowRescale psi (a j)) v))) ⊆
      {z : EuclideanSpace ℝ (Fin 2) |
        |z 0 + z 1| ≤ (2 : ℝ)⁻¹ * (a (j - 1))⁻¹} := by
  have ht : 0 < a j := (ha j).1
  have ht0 : 0 < (2 : ℝ) ^ (-5 : ℤ) * a j := by positivity
  have ht1 : 0 < (2 : ℝ) ^ (5 : ℤ) * a j := by positivity
  let K : RealPlane → ℝ := aux_planeRescale (a j) Psi.kernel
  let p : ℝ → ℝ := aux_windowRescale psi (a j)
  let f : ℝ → ℝ := fun x =>
    aux_windowRescale phi0 ((2 : ℝ) ^ (-5 : ℤ) * a j) x -
      aux_windowRescale phi1 ((2 : ℝ) ^ (5 : ℤ) * a j) x
  have hKmem : MemW0 K := by
    dsimp [K]
    exact aux_planeRescale_memW0 _ Psi.kernel_memW0 ht
  have hpmem : MemW0 p := by
    dsimp [p]
    exact aux_windowRescale_memW0 psi ht
  have hfmem : MemW0 f := by
    dsimp [f]
    exact aux_memW0_sub (aux_windowRescale_memW0 phi0 ht0)
      (aux_windowRescale_memW0 phi1 ht1)
  apply aux_whitneyM3_support_of_formula_and_kills K p f
    ((ha (j - 1)).1) ht (hgap j)
  · intro z
    exact aux_whitneyM3_planeFourier_formula K p f hKmem hpmem hfmem z
  · intro z q hq
    dsimp [K]
    apply aux_whitney_planeRescale_zero_of_coordinate_upper_support Psi.kernel (a j) 8 ht
      (fun z => aux_planeRescale_planeFourier (a j) ht Psi.kernel z)
    · intro u hu q
      have hu' := Psi.fourier_support hu
      unfold aux_productSet aux_annulusOne at hu'
      fin_cases q
      · norm_num at hu' ⊢
        exact hu'.1.2
      · norm_num at hu' ⊢
        exact hu'.2.2
    · calc
        8 * (a j)⁻¹ < 64 * (a j)⁻¹ := by nlinarith [inv_pos.mpr ht]
        _ < |z q| := hq
  · intro z q hq
    dsimp [p]
    apply aux_whitney_windowRescale_zero_of_upper_support psi (a j) 64 ht
      (fun xi => aux_windowRescale_fourier (a j) ht psi xi)
    · intro u hu
      have hu' := hpsi hu
      change 1 / ((2 : ℝ) ^ 6) ≤ |u| ∧ |u| ≤ ((2 : ℝ) ^ 6) * 1 at hu'
      norm_num at hu' ⊢
      exact hu'.2
    · exact hq
  · intro z q hq
    dsimp [f]
    rw [aux_fourier_sub_of_integrable _ _
      (aux_windowRescale_integrable phi0 _ ht0)
      (aux_windowRescale_integrable phi1 _ ht1) (z q)]
    have hzero0 : FourierTransform.fourier (fun x : ℝ =>
        (aux_windowRescale phi0 ((2 : ℝ) ^ (-5 : ℤ) * a j) x : ℂ)) (z q) = 0 := by
      apply aux_windowRescale_fourier_zero_of_inv_lt_abs phi0 hpair.1 ht0 (z q)
      have hscale : (((2 : ℝ) ^ (-5 : ℤ) * a j)⁻¹) = 32 * (a j)⁻¹ := by
        field_simp [ne_of_gt ht]
        norm_num
      rw [hscale]
      calc
        32 * (a j)⁻¹ < 64 * (a j)⁻¹ := by nlinarith [inv_pos.mpr ht]
        _ < |z q| := hq
    have hzero1 : FourierTransform.fourier (fun x : ℝ =>
        (aux_windowRescale phi1 ((2 : ℝ) ^ (5 : ℤ) * a j) x : ℂ)) (z q) = 0 := by
      apply aux_windowRescale_fourier_zero_of_inv_lt_abs phi1 hpair.2.1 ht1 (z q)
      have hscale : (((2 : ℝ) ^ (5 : ℤ) * a j)⁻¹) = (1 / 32 : ℝ) * (a j)⁻¹ := by
        field_simp [ne_of_gt ht]
        norm_num
      rw [hscale]
      calc
        (1 / 32 : ℝ) * (a j)⁻¹ < 64 * (a j)⁻¹ := by nlinarith [inv_pos.mpr ht]
        _ < |z q| := hq
    rw [hzero0, hzero1]
    ring
end Auto
