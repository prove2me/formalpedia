-- Prove2me | solution 1 for PositivityTheory.RL.Frame.quad_diag
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:56:31.798279+00:00
-- url     : https://prove2.me/submissions/5e605454-21ec-4094-9034-fbe2b4fe8f04

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_86.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix ComplexOrder MatrixOrder
open Formalism.BasicNotions.TH GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Frame
theorem solution {α : Type} [Fintype α] [DecidableEq α] (d : α → ℝ) (v : α → ℂ) :
    star v ⬝ᵥ (Matrix.diagonal (fun a => (d a : ℂ))) *ᵥ v = ((∑ a, d a * Complex.normSq (v a) : ℝ) : ℂ) := by
  rw [dotProduct, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mulVec_diagonal, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
  simp only [Pi.star_apply, RCLike.star_def]
  ring
