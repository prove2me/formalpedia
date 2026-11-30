-- Prove2me | solution 1 for Auto.inductPositiveTermsReductionWhitney
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:05:06.01799+00:00
-- url     : https://prove2.me/submissions/8525c39b-1e98-4058-889b-49da6ad39fca

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_9b.hex_bd.Thm_Auto_liftPlaneKernel_memW0
public import Theorems.hex_9a.hex_ed.Thm_Auto_aux_planeRescale_memW0
public import Theorems.hex_d0.hex_1e.Thm_Auto_inductPositiveTermsReductionWhitneyGap
public import Theorems.hex_b0.hex_b7.Thm_Auto_aux_kernelSequenceSeminorm_residue_le
public import Theorems.hex_53.hex_bc.Thm_Auto_aux_pow_two_mul_le_shift
public import Theorems.hex_bd.hex_b6.Thm_Auto_aux_pow_two_mul_shift_le


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (a : ℤ → ℝ) (ha : SpacedSequence a)
    (phi0 phi1 : SchwartzMap ℝ ℝ) (hpair : uniPair phi0 phi1)
    (Psi : WhitneyKernelData) :
    kernelSequenceSeminorm n 1 (by omega) (by omega)
      (aux_whitneySequence Psi.kernel a) ≤
        ENNReal.ofReal (C_inductPositiveTermsReductionWhitney n) := by
  classical
  let aS : Fin 11 → ℤ → ℝ := fun s j => a (11 * j + (s.1 : ℤ))
  have haS (s : Fin 11) : SpacedSequence (aS s) := by
    intro j
    constructor
    · dsimp [aS]
      exact (ha _).1
    · calc
        2 * aS s j ≤ (2 : ℝ) ^ 11 * aS s j :=
          mul_le_mul_of_nonneg_right (by norm_num) (le_of_lt (ha _).1)
        _ ≤ aS s (j + 1) := by
          dsimp [aS]
          convert aux_pow_two_mul_le_shift ha (11 * j + (s.1 : ℤ)) 11 using 1; ring_nf
  have hgap (s : Fin 11) : ∀ j : ℤ,
      (2 : ℝ) ^ 11 * aS s (j - 1) ≤ aS s j := by
    intro j
    dsimp [aS]
    convert aux_pow_two_mul_shift_le ha (11 * j + (s.1 : ℤ)) 11 using 1; ring_nf
  have hM : MemKernelSequence 1 (aux_whitneySequence Psi.kernel a) := by
    intro j
    dsimp [aux_whitneySequence]
    exact liftPlaneKernel_memW0 _
      (aux_planeRescale_memW0 _ Psi.kernel_memW0 (ha j).1)
  have hbound (s : Fin 11) :
      kernelSequenceSeminorm n 1 (by omega) (by omega)
        (fun j => aux_whitneySequence Psi.kernel a (11 * j + (s.1 : ℤ))) ≤
          ENNReal.ofReal (C_inductPositiveTermsReductionWhitneyGap n) := by
    have hmain := inductPositiveTermsReductionWhitneyGap hn (aS s) (haS s)
      (hgap s) phi0 phi1 hpair Psi
    have hseq :
        (fun j => aux_whitneySequence Psi.kernel a (11 * j + (s.1 : ℤ))) =
          aux_whitneySequence Psi.kernel (aS s) := by
      funext j
      simp [aux_whitneySequence, aS]
    rw [hseq]
    exact hmain
  have hmain := aux_kernelSequenceSeminorm_residue_le hn
    (aux_whitneySequence Psi.kernel a) hM
    (C_inductPositiveTermsReductionWhitneyGap n) hbound
  simpa [C_inductPositiveTermsReductionWhitney] using hmain
end Auto
