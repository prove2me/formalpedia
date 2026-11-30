-- Prove2me | solution 1 for Auto.aux_reduction_hzero_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:50:19.385307+00:00
-- url     : https://prove2.me/submissions/995cd77e-e48d-47bf-b952-191a404fe054

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_d1.hex_7f.Thm_Auto_rhoKernelsReduction
public import Theorems.hex_64.hex_fb.Thm_Auto_aux_reduction_hzero_integrand_factor
public import Theorems.hex_ba.hex_0e.Thm_Auto_aux_reduction_hzero_kernel_factor_bound
public import Theorems.hex_d4.hex_fb.Thm_Auto_aux_reduction_hzero_Crho_nonneg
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
    (D : ReductionData) (j : ℤ) (w0 w1 p : ℝ) :
    |rhoKernel n D.a 0 j (w0 + p) * D.kernel j (-w1 - p, w1 - p)| ≤
      C_rhoKernelsReduction * ∑ q ∈ D.triples,
        aux_reduction_hzero_integrand D q j w0 w1 p := by
  let A2 : ℝ :=
    scaledBracketBumpReal 2 (D.a (j - 1)) (w0 + p) +
      scaledBracketBumpReal 2 (D.a j) (w0 + p)
  let A : ℝ :=
    scaledBracketBumpReal (7 / 6 : ℝ) (D.a (j - 1)) (w0 + p) +
      scaledBracketBumpReal (7 / 6 : ℝ) (D.a j) (w0 + p)
  let K : ℝ := ∑ q ∈ D.triples,
    scaledBracketBumpReal (3 / 2 : ℝ) (q.left j)
        ((W q.orientation (-w1 - p, w1 - p)).1) *
      scaledBracketBumpReal (3 / 2 : ℝ) (q.right j)
        ((W q.orientation (-w1 - p, w1 - p)).2)
  let L : ℝ := ∑ q ∈ D.triples,
    aux_reduction_hzero_kernel_factor q j w1 p
  let F : ℝ := ∑ q ∈ D.triples,
    aux_reduction_hzero_integrand D q j w0 w1 p
  have hrhoRaw := (rhoKernelsReduction hn D.a D.a_spaced 0 j).2.2 (w0 + p)
  have hrho : |rhoKernel n D.a 0 j (w0 + p)| ≤ C_rhoKernelsReduction * A2 := by
    simpa [A, A2, rhoLowerScale, rhoUpperScale] using hrhoRaw
  have hkernelRaw := D.kernel_decay j (-w1 - p, w1 - p)
  have hkernel : |D.kernel j (-w1 - p, w1 - p)| ≤ K := by
    simpa [K] using hkernelRaw
  have hC : 0 ≤ C_rhoKernelsReduction := aux_reduction_hzero_Crho_nonneg
  have hA2non : 0 ≤ A2 := by
    dsimp [A2]
    exact add_nonneg
      (aux_scaledBracketBumpReal_nonneg _ _ _ (D.a_spaced (j - 1) |>.1))
      (aux_scaledBracketBumpReal_nonneg _ _ _ (D.a_spaced j |>.1))
  have hAnon : 0 ≤ A := by
    dsimp [A]
    exact add_nonneg
      (aux_scaledBracketBumpReal_nonneg _ _ _ (D.a_spaced (j - 1) |>.1))
      (aux_scaledBracketBumpReal_nonneg _ _ _ (D.a_spaced j |>.1))
  have hKnon : 0 ≤ K := by
    dsimp [K]
    apply Finset.sum_nonneg
    intro q hq
    exact mul_nonneg
      (aux_scaledBracketBumpReal_nonneg _ _ _ (q.left_spaced j |>.1))
      (aux_scaledBracketBumpReal_nonneg _ _ _ (q.right_spaced j |>.1))
  have hA : A2 ≤ A := by
    dsimp [A2, A]
    apply add_le_add
    · exact aux_scaledBracketBumpReal_exponent_reduce (7 / 6 : ℝ) 2
        (D.a (j - 1)) (w0 + p) (D.a_spaced (j - 1) |>.1) (by norm_num)
    · exact aux_scaledBracketBumpReal_exponent_reduce (7 / 6 : ℝ) 2
        (D.a j) (w0 + p) (D.a_spaced j |>.1) (by norm_num)
  have hK : K ≤ L := by
    dsimp [K, L]
    apply Finset.sum_le_sum
    intro q hq
    exact aux_reduction_hzero_kernel_factor_bound q j w1 p
  have hF : F = A * L := by
    calc
      F = ∑ q ∈ D.triples,
          A * aux_reduction_hzero_kernel_factor q j w1 p := by
        dsimp [F]
        apply Finset.sum_congr rfl
        intro q hq
        rw [aux_reduction_hzero_integrand_factor]
      _ = A * L := by
        dsimp [L]
        rw [Finset.mul_sum]
  have hraw : |rhoKernel n D.a 0 j (w0 + p) * D.kernel j (-w1 - p, w1 - p)| ≤
      (C_rhoKernelsReduction * A2) * K := by
    rw [abs_mul]
    exact mul_le_mul hrho hkernel (abs_nonneg _) (mul_nonneg hC hA2non)
  calc
    |rhoKernel n D.a 0 j (w0 + p) * D.kernel j (-w1 - p, w1 - p)| ≤
        (C_rhoKernelsReduction * A2) * K := hraw
    _ = (C_rhoKernelsReduction * K) * A2 := by ring
    _ ≤ (C_rhoKernelsReduction * K) * A :=
      mul_le_mul_of_nonneg_left hA (mul_nonneg hC hKnon)
    _ = (C_rhoKernelsReduction * A) * K := by ring
    _ ≤ (C_rhoKernelsReduction * A) * L :=
      mul_le_mul_of_nonneg_left hK (mul_nonneg hC hAnon)
    _ = C_rhoKernelsReduction * F := by rw [hF]; ring
    _ = C_rhoKernelsReduction * ∑ q ∈ D.triples,
        aux_reduction_hzero_integrand D q j w0 w1 p := by rfl
end Auto
