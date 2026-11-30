-- Prove2me | solution 1 for Auto.aux_caseOne_u0_rho_occurrence_of_package
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:17:46.006652+00:00
-- url     : https://prove2.me/submissions/78ab8362-84c1-458f-96a3-aa25048a5588

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_2f.hex_62.Thm_Auto_aux_nMultiplierRho_positive_difference_bound
public import Theorems.hex_a7.hex_89.Thm_Auto_aux_caseOne_move_twoPi_out
public import Theorems.hex_93.hex_e9.Thm_Auto_aux_caseOne_u0_occurrence_of_package
public import Theorems.hex_c0.hex_a7.Thm_Auto_aux_caseOne_u0_real_integrand_integrable
public import Theorems.hex_bd.hex_58.Thm_Auto_aux_C_gaussianBumpEstimate_nonneg
public import Theorems.hex_0a.hex_02.Thm_Auto_aux_C_secondGaussianEstimate_nonneg
public import Theorems.hex_4b.hex_8b.Thm_Auto_aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq
public import Theorems.hex_a4.hex_18.Thm_Auto_aux_le_maxUpTo
public import Theorems.hex_22.hex_05.Thm_Auto_aux_scaledBracketBump_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (j : ℤ) (hpositive : 0 < ι.1.1)
    (P : Multiset (SequencePair × Fin 2)) (hP : aux_HKernelGaussianBound γ i P)
    (q : SequencePair × Fin 2) (hqmem : q ∈ P) (hqu : q.2 = 0)
    (lambda : ℝ)
    (hlambda : lambda = (2 : ℝ) ^ ι.1.1 *
      γ.scales i 1 (j + (geometricDelta γ : ℤ))) (w0 w1 : ℝ) :
    (∫ p : ℝ,
      |nMultiplierRho γ hkn ι i j (w0 + p) - nMultiplierRho γ hkn ι i j w0| *
        aux_kernelBracketProduct q j (-w1 - p, w1 - p)) ≤
      (32 * Real.pi * C_standardBumpPropertiesTilde 0 2 *
        C_meanFourScaleGaussianKernel 2) *
          Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) *
          max (C_twoBumpEstimate (3 / 2) (3 / 2) + 4)
            (4 * C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
              C_twoBumpEstimate (3 / 2) (3 / 2)) *
          ∑ r : Fin 5,
            aux_caseOneExactSlotTerm
              (fun k => (2 : ℝ) ^ ι.1.1 *
                γ.scales i 1 (k + (geometricDelta γ : ℤ))) q j
              (w0 - w1, w0 + w1) r := by
  let A : ℝ := C_standardBumpPropertiesTilde 0 2 * C_meanFourScaleGaussianKernel 2
  let t0 : ℝ := q.1 0 j
  let t1 : ℝ := q.1 1 j
  let f : ℝ → ℝ := fun p =>
    |nMultiplierRho γ hkn ι i j (w0 + p) - nMultiplierRho γ hkn ι i j w0| *
      aux_kernelBracketProduct q j (-w1 - p, w1 - p)
  let g : ℝ → ℝ := fun p =>
    min 1 (lambda⁻¹ * |p|) *
      (scaledBracketBumpReal 2 lambda w0 +
        scaledBracketBumpReal 2 lambda (w0 + p)) *
      scaledBracketBumpReal 2 t0 (-w1 - p) *
      scaledBracketBumpReal 2 t1 (w1 - p)
  rcases hP.1 q hqmem with ⟨hqball0, hqball1⟩
  have ht0 : 0 < t0 := by simpa [t0] using hqball0.1 j |>.1
  have ht1 : 0 < t1 := by simpa [t1] using hqball1.1 j |>.1
  have hlambda_pos : 0 < lambda := by
    rw [hlambda]
    exact mul_pos (zpow_pos (by norm_num) _) ((γ.scales_spaced i 1) _).1
  have hA : 0 ≤ A := by
    have hK : 0 ≤ C_meanValueBumpEstimate 2 := by
      unfold C_meanValueBumpEstimate
      positivity
    have hM : 0 ≤ aux_maxUpTo C_gaussianBumpEstimate 2 :=
      (aux_C_gaussianBumpEstimate_nonneg 0).trans
        (aux_le_maxUpTo C_gaussianBumpEstimate (Nat.zero_le _))
    have hT : 0 ≤ aux_maxUpTo
        (fun l => (2 : ℝ) ^ l * C_secondGaussianEstimate l) 2 := by
      have hzero : 0 ≤ (2 : ℝ) ^ 0 * C_secondGaussianEstimate 0 := by
        simpa using aux_C_secondGaussianEstimate_nonneg 0
      exact hzero.trans
        (aux_le_maxUpTo (fun l => (2 : ℝ) ^ l * C_secondGaussianEstimate l)
          (Nat.zero_le _))
    have hmean : 0 ≤ C_meanFourScaleGaussianKernel 2 := by
      unfold C_meanFourScaleGaussianKernel
      exact add_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) hK) hM)
        (mul_nonneg (mul_nonneg (by norm_num) hK) hT)
    dsimp [A]
    rw [show C_standardBumpPropertiesTilde 0 2 = (2 : ℝ) ^ (18 : ℕ) by
      norm_num [C_standardBumpPropertiesTilde]]
    positivity
  have hqterm (p : ℝ) :
      aux_kernelBracketProduct q j (-w1 - p, w1 - p) =
        scaledBracketBump 2 t0 (-w1 - p) *
          scaledBracketBump 2 t1 (w1 - p) := by
    dsimp [t0, t1]
    simp [aux_kernelBracketProduct, hqu, W]
  have hfnon (p : ℝ) : 0 ≤ f p := by
    dsimp [f]
    rw [hqterm]
    exact mul_nonneg (abs_nonneg _)
      (mul_nonneg (aux_scaledBracketBump_nonneg 2 ht0 _)
        (aux_scaledBracketBump_nonneg 2 ht1 _))
  have hpoint (p : ℝ) : f p ≤ (2 * Real.pi * A) * g p := by
    have hrho := aux_nMultiplierRho_positive_difference_bound γ hkn ι i j
      (ne_of_gt hpositive) hpositive w0 p
    rw [← hlambda] at hrho
    have hqnon : 0 ≤ aux_kernelBracketProduct q j (-w1 - p, w1 - p) := by
      rw [hqterm]
      exact mul_nonneg (aux_scaledBracketBump_nonneg 2 ht0 _)
        (aux_scaledBracketBump_nonneg 2 ht1 _)
    have hmul := mul_le_mul_of_nonneg_right hrho hqnon
    have hB : 0 ≤
        (scaledBracketBump 2 lambda (w0 + p) + scaledBracketBump 2 lambda w0) *
          aux_kernelBracketProduct q j (-w1 - p, w1 - p) := by
      apply mul_nonneg
      · exact add_nonneg (aux_scaledBracketBump_nonneg 2 hlambda_pos _)
          (aux_scaledBracketBump_nonneg 2 hlambda_pos _)
      · exact hqnon
    have hpi := aux_caseOne_move_twoPi_out (A := A) (lambda := lambda) (y := p)
      (B := (scaledBracketBump 2 lambda (w0 + p) + scaledBracketBump 2 lambda w0) *
        aux_kernelBracketProduct q j (-w1 - p, w1 - p)) hA hlambda_pos hB
    have hconvert :
        (scaledBracketBump 2 lambda (w0 + p) + scaledBracketBump 2 lambda w0) *
            aux_kernelBracketProduct q j (-w1 - p, w1 - p) =
          (scaledBracketBumpReal 2 lambda w0 +
            scaledBracketBumpReal 2 lambda (w0 + p)) *
              scaledBracketBumpReal 2 t0 (-w1 - p) *
                scaledBracketBumpReal 2 t1 (w1 - p) := by
      rw [hqterm]
      rw [← aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq,
        ← aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq,
        ← aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq,
        ← aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq]
      ring
    dsimp [f, g]
    have hmul' :
        |nMultiplierRho γ hkn ι i j (w0 + p) - nMultiplierRho γ hkn ι i j w0| *
            aux_kernelBracketProduct q j (-w1 - p, w1 - p) ≤
          (C_standardBumpPropertiesTilde 0 2 * C_meanFourScaleGaussianKernel 2 *
            min 1 (2 * Real.pi * lambda⁻¹ * |p|)) *
              ((scaledBracketBump 2 lambda (w0 + p) + scaledBracketBump 2 lambda w0) *
                aux_kernelBracketProduct q j (-w1 - p, w1 - p)) := by
      calc
        _ ≤ C_standardBumpPropertiesTilde 0 2 * C_meanFourScaleGaussianKernel 2 *
            min 1 (2 * Real.pi * lambda⁻¹ * |p|) *
              (scaledBracketBump 2 lambda (w0 + p) + scaledBracketBump 2 lambda w0) *
                aux_kernelBracketProduct q j (-w1 - p, w1 - p) := hmul
        _ = _ := by ring
    calc
      |nMultiplierRho γ hkn ι i j (w0 + p) - nMultiplierRho γ hkn ι i j w0| *
          aux_kernelBracketProduct q j (-w1 - p, w1 - p) ≤
          A * min 1 (2 * Real.pi * lambda⁻¹ * |p|) *
            ((scaledBracketBump 2 lambda (w0 + p) + scaledBracketBump 2 lambda w0) *
              aux_kernelBracketProduct q j (-w1 - p, w1 - p)) := by
            dsimp [A]
            exact hmul'
      _ ≤ (2 * Real.pi * A) * min 1 (lambda⁻¹ * |p|) *
            ((scaledBracketBump 2 lambda (w0 + p) + scaledBracketBump 2 lambda w0) *
              aux_kernelBracketProduct q j (-w1 - p, w1 - p)) := hpi
      _ = (2 * Real.pi * A) *
            (min 1 (lambda⁻¹ * |p|) *
              ((scaledBracketBump 2 lambda (w0 + p) + scaledBracketBump 2 lambda w0) *
                aux_kernelBracketProduct q j (-w1 - p, w1 - p))) := by ring
      _ = (2 * Real.pi * A) *
            (min 1 (lambda⁻¹ * |p|) *
              ((scaledBracketBumpReal 2 lambda w0 +
                scaledBracketBumpReal 2 lambda (w0 + p)) *
                  scaledBracketBumpReal 2 t0 (-w1 - p) *
                    scaledBracketBumpReal 2 t1 (w1 - p))) := by rw [hconvert]
      _ = (2 * Real.pi * A) *
            (min 1 (lambda⁻¹ * |p|) *
              (scaledBracketBumpReal 2 lambda w0 +
                scaledBracketBumpReal 2 lambda (w0 + p)) *
                scaledBracketBumpReal 2 t0 (-w1 - p) *
                  scaledBracketBumpReal 2 t1 (w1 - p)) := by ring
  have hg : Integrable g := by
    simpa [g] using aux_caseOne_u0_real_integrand_integrable
      w0 w1 lambda t0 t1 hlambda_pos ht0 ht1
  have hmajor : Integrable (fun p : ℝ => (2 * Real.pi * A) * g p) :=
    hg.const_mul (2 * Real.pi * A)
  have hint : (∫ p : ℝ, f p) ≤ ∫ p : ℝ, (2 * Real.pi * A) * g p :=
    integral_mono_of_nonneg (ae_of_all _ hfnon) hmajor (ae_of_all _ hpoint)
  have hgeq : (∫ p : ℝ, g p) =
      ∫ p : ℝ, min 1 (lambda⁻¹ * |p|) *
        (scaledBracketBumpReal 2 lambda w0 +
          scaledBracketBumpReal 2 lambda (w0 + p)) *
        scaledBracketBump 2 (q.1 0 j) (-w1 - p) *
        scaledBracketBump 2 (q.1 1 j) (w1 - p) := by
    apply integral_congr_ae
    filter_upwards [] with p
    dsimp [g, t0, t1]
    rw [aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq (q.1 0 j) (-w1 - p),
      aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq (q.1 1 j) (w1 - p)]
  have hnorm := aux_caseOne_u0_occurrence_of_package γ hkn ι i j hpositive
    P hP q hqmem hqu lambda hlambda w0 w1
  have hfactor : 0 ≤ 2 * Real.pi * A :=
    mul_nonneg (mul_nonneg (by positivity) (by positivity)) hA
  change (∫ p : ℝ, f p) ≤ _
  calc
    (∫ p : ℝ, f p) ≤ ∫ p : ℝ, (2 * Real.pi * A) * g p := hint
    _ = (2 * Real.pi * A) * ∫ p : ℝ, g p := by rw [integral_const_mul]
    _ = (2 * Real.pi * A) *
        (∫ p : ℝ, min 1 (lambda⁻¹ * |p|) *
          (scaledBracketBumpReal 2 lambda w0 +
            scaledBracketBumpReal 2 lambda (w0 + p)) *
          scaledBracketBump 2 (q.1 0 j) (-w1 - p) *
          scaledBracketBump 2 (q.1 1 j) (w1 - p)) := by rw [hgeq]
    _ ≤ (2 * Real.pi * A) *
        (16 * Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) *
          max (C_twoBumpEstimate (3 / 2) (3 / 2) + 4)
            (4 * C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
              C_twoBumpEstimate (3 / 2) (3 / 2)) *
          ∑ r : Fin 5,
            aux_caseOneExactSlotTerm
              (fun k => (2 : ℝ) ^ ι.1.1 *
                γ.scales i 1 (k + (geometricDelta γ : ℤ))) q j
              (w0 - w1, w0 + w1) r) :=
      mul_le_mul_of_nonneg_left hnorm hfactor
    _ = (32 * Real.pi * C_standardBumpPropertiesTilde 0 2 *
        C_meanFourScaleGaussianKernel 2) *
          Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) *
          max (C_twoBumpEstimate (3 / 2) (3 / 2) + 4)
            (4 * C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
              C_twoBumpEstimate (3 / 2) (3 / 2)) *
          ∑ r : Fin 5,
            aux_caseOneExactSlotTerm
              (fun k => (2 : ℝ) ^ ι.1.1 *
                γ.scales i 1 (k + (geometricDelta γ : ℤ))) q j
              (w0 - w1, w0 + w1) r := by
      dsimp [A]
      ring
end Auto
