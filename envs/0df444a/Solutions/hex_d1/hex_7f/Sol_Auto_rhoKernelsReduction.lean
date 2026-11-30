-- Prove2me | solution 1 for Auto.rhoKernelsReduction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:41:17.220133+00:00
-- url     : https://prove2.me/submissions/4897b0f4-4a75-4b1f-b9a2-0c6b1e50f6a5

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_60.hex_dd.Thm_Auto_aux_rho_kernels_reduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) (a : ℤ → ℝ)
    (ha : SpacedSequence a) (h : ℕ) (j : ℤ) :
    MemW0 (rhoKernel n a h j) ∧
      (∀ x p : ℝ, 1 ≤ h →
        |rhoKernel n a h j (x + p) - rhoKernel n a h j x| ≤
          C_rhoKernelsReduction * min 1 ((rhoUpperScale a h j)⁻¹ * |p|) *
            (scaledBracketBumpReal 2 (rhoUpperScale a h j) (x + p) +
              scaledBracketBumpReal 2 (rhoUpperScale a h j) x)) ∧
      ∀ x : ℝ, |rhoKernel n a h j x| ≤
        C_rhoKernelsReduction *
          (scaledBracketBumpReal 2 (rhoLowerScale a h j) x +
            scaledBracketBumpReal 2 (rhoUpperScale a h j) x) := by
  exact aux_rho_kernels_reduction hn a ha h j
end Auto
