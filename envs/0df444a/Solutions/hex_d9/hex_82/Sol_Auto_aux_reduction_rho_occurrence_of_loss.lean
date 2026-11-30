-- Prove2me | solution 1 for Auto.aux_reduction_rho_occurrence_of_loss
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:42:18.435765+00:00
-- url     : https://prove2.me/submissions/b08c657e-d8f2-4eb1-9825-e6299fc38c56

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_d1.hex_7f.Thm_Auto_rhoKernelsReduction
public import Theorems.hex_b5.hex_f9.Thm_Auto_aux_reduction_Crho_nonneg
public import Theorems.hex_93.hex_a4.Thm_Auto_aux_scaledBracketBumpReal_exponent_reduce
public import Theorems.hex_4c.hex_88.Thm_Auto_aux_scaledBracketBumpReal_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (D : ReductionData) (h : ℕ) (hh : 1 ≤ h) (j : ℤ)
    (t0 t1 x0 x1 w0 p : ℝ) (ht0 : 0 < t0) (ht1 : 0 < t1)
    (hloss :
      min 1 (((2 : ℝ) ^ h * D.a j)⁻¹ * |p|) *
          scaledBracketBumpReal (3 / 2 : ℝ) t0 x0 *
            scaledBracketBumpReal (3 / 2 : ℝ) t1 x1 ≤
        2 * Real.rpow 2 (-((h : ℝ) / 3)) *
          scaledBracketBumpReal (7 / 6 : ℝ) t0 x0 *
            scaledBracketBumpReal (7 / 6 : ℝ) t1 x1) :
    |rhoKernel n D.a h j (w0 + p) - rhoKernel n D.a h j w0| *
        (scaledBracketBumpReal (3 / 2 : ℝ) t0 x0 *
          scaledBracketBumpReal (3 / 2 : ℝ) t1 x1) ≤
      C_rhoKernelsReduction * (2 * Real.rpow 2 (-((h : ℝ) / 3))) *
        ((scaledBracketBumpReal (7 / 6 : ℝ) ((2 : ℝ) ^ h * D.a j) w0 +
          scaledBracketBumpReal (7 / 6 : ℝ) ((2 : ℝ) ^ h * D.a j) (w0 + p)) *
          scaledBracketBumpReal (7 / 6 : ℝ) t0 x0 *
            scaledBracketBumpReal (7 / 6 : ℝ) t1 x1) := by
  let lam : ℝ := (2 : ℝ) ^ h * D.a j
  let r : ℝ := Real.rpow 2 (-((h : ℝ) / 3))
  have hlam : 0 < lam := by
    dsimp [lam]
    exact mul_pos (pow_pos (by norm_num) _) (D.a_spaced j).1
  have hC : 0 ≤ C_rhoKernelsReduction := aux_reduction_Crho_nonneg
  have hr : 0 ≤ r := by
    dsimp [r]
    positivity
  have hrho := (rhoKernelsReduction hn D.a D.a_spaced h j).2.1 w0 p hh
  dsimp [lam, r] at hrho ⊢
  rw [rhoUpperScale] at hrho
  have hkernel : 0 ≤ scaledBracketBumpReal (3 / 2 : ℝ) t0 x0 *
      scaledBracketBumpReal (3 / 2 : ℝ) t1 x1 :=
    mul_nonneg (aux_scaledBracketBumpReal_nonneg _ _ _ ht0)
      (aux_scaledBracketBumpReal_nonneg _ _ _ ht1)
  have hmul := mul_le_mul_of_nonneg_right hrho hkernel
  have hreduce0 := aux_scaledBracketBumpReal_exponent_reduce (3 / 2 : ℝ) 2
    lam w0 hlam (by norm_num)
  have hreduce1 := aux_scaledBracketBumpReal_exponent_reduce (3 / 2 : ℝ) 2
    lam (w0 + p) hlam (by norm_num)
  have hsum : scaledBracketBumpReal 2 lam (w0 + p) +
      scaledBracketBumpReal 2 lam w0 ≤
      scaledBracketBumpReal (3 / 2 : ℝ) lam w0 +
        scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 + p) := by
    calc
      scaledBracketBumpReal 2 lam (w0 + p) +
          scaledBracketBumpReal 2 lam w0 ≤
          scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 + p) +
            scaledBracketBumpReal (3 / 2 : ℝ) lam w0 :=
        add_le_add hreduce1 hreduce0
      _ = _ := by ring
  have hsum0 : 0 ≤ scaledBracketBumpReal (3 / 2 : ℝ) lam w0 +
      scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 + p) :=
    add_nonneg (aux_scaledBracketBumpReal_nonneg _ _ _ hlam)
      (aux_scaledBracketBumpReal_nonneg _ _ _ hlam)
  have hfirst : C_rhoKernelsReduction * min 1 (lam⁻¹ * |p|) *
      (scaledBracketBumpReal 2 lam (w0 + p) + scaledBracketBumpReal 2 lam w0) *
      (scaledBracketBumpReal (3 / 2 : ℝ) t0 x0 *
        scaledBracketBumpReal (3 / 2 : ℝ) t1 x1) ≤
      C_rhoKernelsReduction * min 1 (lam⁻¹ * |p|) *
      (scaledBracketBumpReal (3 / 2 : ℝ) lam w0 +
        scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 + p)) *
      (scaledBracketBumpReal (3 / 2 : ℝ) t0 x0 *
        scaledBracketBumpReal (3 / 2 : ℝ) t1 x1) := by
    gcongr
  have hafter : C_rhoKernelsReduction * min 1 (lam⁻¹ * |p|) *
      (scaledBracketBumpReal (3 / 2 : ℝ) lam w0 +
        scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 + p)) *
      (scaledBracketBumpReal (3 / 2 : ℝ) t0 x0 *
        scaledBracketBumpReal (3 / 2 : ℝ) t1 x1) ≤
      C_rhoKernelsReduction * (2 * r) *
        ((scaledBracketBumpReal (3 / 2 : ℝ) lam w0 +
          scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 + p)) *
          scaledBracketBumpReal (7 / 6 : ℝ) t0 x0 *
            scaledBracketBumpReal (7 / 6 : ℝ) t1 x1) := by
    have hC' : 0 ≤ C_rhoKernelsReduction *
        (scaledBracketBumpReal (3 / 2 : ℝ) lam w0 +
          scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 + p)) := mul_nonneg hC hsum0
    calc
      C_rhoKernelsReduction * min 1 (lam⁻¹ * |p|) *
          (scaledBracketBumpReal (3 / 2 : ℝ) lam w0 +
            scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 + p)) *
          (scaledBracketBumpReal (3 / 2 : ℝ) t0 x0 *
            scaledBracketBumpReal (3 / 2 : ℝ) t1 x1) =
          (C_rhoKernelsReduction *
            (scaledBracketBumpReal (3 / 2 : ℝ) lam w0 +
              scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 + p))) *
            (min 1 (lam⁻¹ * |p|) *
              scaledBracketBumpReal (3 / 2 : ℝ) t0 x0 *
                scaledBracketBumpReal (3 / 2 : ℝ) t1 x1) := by ring
      _ ≤ (C_rhoKernelsReduction *
            (scaledBracketBumpReal (3 / 2 : ℝ) lam w0 +
              scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 + p))) *
            (2 * r * scaledBracketBumpReal (7 / 6 : ℝ) t0 x0 *
              scaledBracketBumpReal (7 / 6 : ℝ) t1 x1) :=
        mul_le_mul_of_nonneg_left (by simpa [lam, r] using hloss) hC'
      _ = C_rhoKernelsReduction * (2 * r) *
          ((scaledBracketBumpReal (3 / 2 : ℝ) lam w0 +
            scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 + p)) *
            scaledBracketBumpReal (7 / 6 : ℝ) t0 x0 *
              scaledBracketBumpReal (7 / 6 : ℝ) t1 x1) := by ring
  have hreduce0' := aux_scaledBracketBumpReal_exponent_reduce (7 / 6 : ℝ) (3 / 2 : ℝ)
    lam w0 hlam (by norm_num)
  have hreduce1' := aux_scaledBracketBumpReal_exponent_reduce (7 / 6 : ℝ) (3 / 2 : ℝ)
    lam (w0 + p) hlam (by norm_num)
  have hsum' : scaledBracketBumpReal (3 / 2 : ℝ) lam w0 +
      scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 + p) ≤
      scaledBracketBumpReal (7 / 6 : ℝ) lam w0 +
        scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + p) :=
    add_le_add hreduce0' hreduce1'
  have hpost : 0 ≤ scaledBracketBumpReal (7 / 6 : ℝ) t0 x0 *
      scaledBracketBumpReal (7 / 6 : ℝ) t1 x1 :=
    mul_nonneg (aux_scaledBracketBumpReal_nonneg _ _ _ ht0)
      (aux_scaledBracketBumpReal_nonneg _ _ _ ht1)
  calc
    |rhoKernel n D.a h j (w0 + p) - rhoKernel n D.a h j w0| *
        (scaledBracketBumpReal (3 / 2 : ℝ) t0 x0 *
          scaledBracketBumpReal (3 / 2 : ℝ) t1 x1) ≤
      C_rhoKernelsReduction * min 1 (lam⁻¹ * |p|) *
        (scaledBracketBumpReal 2 lam (w0 + p) + scaledBracketBumpReal 2 lam w0) *
        (scaledBracketBumpReal (3 / 2 : ℝ) t0 x0 *
          scaledBracketBumpReal (3 / 2 : ℝ) t1 x1) := by
        convert hmul using 1
    _ ≤ _ := hfirst
    _ ≤ _ := hafter
    _ ≤ C_rhoKernelsReduction * (2 * r) *
        ((scaledBracketBumpReal (7 / 6 : ℝ) lam w0 +
          scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + p)) *
          scaledBracketBumpReal (7 / 6 : ℝ) t0 x0 *
            scaledBracketBumpReal (7 / 6 : ℝ) t1 x1) := by
      apply mul_le_mul_of_nonneg_left
      · calc
          (scaledBracketBumpReal (3 / 2 : ℝ) lam w0 +
              scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 + p)) *
              scaledBracketBumpReal (7 / 6 : ℝ) t0 x0 *
                scaledBracketBumpReal (7 / 6 : ℝ) t1 x1 =
              (scaledBracketBumpReal (3 / 2 : ℝ) lam w0 +
                scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 + p)) *
                (scaledBracketBumpReal (7 / 6 : ℝ) t0 x0 *
                  scaledBracketBumpReal (7 / 6 : ℝ) t1 x1) := by ring
          _ ≤ (scaledBracketBumpReal (7 / 6 : ℝ) lam w0 +
                scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + p)) *
                (scaledBracketBumpReal (7 / 6 : ℝ) t0 x0 *
                  scaledBracketBumpReal (7 / 6 : ℝ) t1 x1) :=
              mul_le_mul_of_nonneg_right hsum' hpost
          _ = _ := by ring
      · exact mul_nonneg hC (mul_nonneg (by positivity) hr)
end Auto
