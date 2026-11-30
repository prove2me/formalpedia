-- Prove2me | solution 1 for Auto.symmetric_ergodic_jump_estimate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:26:55.118528+00:00
-- url     : https://prove2.me/submissions/a4bedf70-2fff-41c2-a31e-72549dc265ad

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_2a.hex_fc.Thm_Auto_ergodic_jump_estimate_interpolation
public import Theorems.hex_8b.hex_08.Thm_Auto_aux_symmetric_exponent_conditions
public import Theorems.hex_76.hex_3c.Thm_Auto_aux_packLpCMLM_apply
attribute [local simp] Auto.aux_packLpCMLM_apply



set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (X : Type u) [MeasurableSpace X] (μ : Measure X)
    (S : aux_ErgodicSystem X μ n) (J : ℕ) (hJ : 0 < J)
    (N : Fin (J + 1) → ℕ) (hN : StrictMono N) (hNpos : ∀ j, 0 < N j)
    (f : Fin n → X → ℂ) (hf : ∀ i, MemLp (f i) (2 * n : ℝ≥0∞) μ) :
    aux_ergodicJumpEnergy S N f ≤
      ENNReal.ofReal (C_symmetric_ergodic_jump_estimate n) *
        ENNReal.ofReal (jumpGrowth n J) *
          ∏ i, eLpNorm (f i) (2 * n : ℝ≥0∞) μ ^ 2 := by
  obtain ⟨hp, hsum, hlower⟩ := aux_symmetric_exponent_conditions hn
  have hconstant : C_symmetric_ergodic_jump_estimate n =
      C_ergodic_jump_estimate_interpolation n
        (fun _ : Fin n ↦ (2 * n : ℝ≥0∞)) := by
    dsimp [C_symmetric_ergodic_jump_estimate,
      C_ergodic_jump_estimate_interpolation,
      C_calderon_transference_external,
      Auto.calderonTransferenceConstant,
      C_interpolated_real_variable_estimate]
    have hpow_add (a b : ℕ) :
        (2 : ℝ) ^ (a + b) = (2 : ℝ) ^ a * (2 : ℝ) ^ b := by
      exact pow_add 2 a b
    calc
      (2 : ℝ) ^ (8 * n + 672) =
          (2 : ℝ) ^ (2 * n + (4 * n + 6) + (2 * n + 666)) := by
            rw [show 8 * n + 672 = 2 * n + (4 * n + 6) + (2 * n + 666) by omega]
      _ = (2 : ℝ) ^ (2 * n + (4 * n + 6)) *
          (2 : ℝ) ^ (2 * n + 666) := hpow_add _ _
      _ = ((2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (4 * n + 6)) *
          ((2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ 666) := by
            rw [hpow_add (2 * n) (4 * n + 6), hpow_add (2 * n) 666]
  rw [hconstant]
  simpa using
    ergodic_jump_estimate_interpolation hn
      (fun _ : Fin n ↦ (2 * n : ℝ≥0∞)) hp hsum hlower
      X μ S J hJ N hN hNpos f hf
end Auto
