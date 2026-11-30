-- Prove2me | solution 1 for GlobalTheory.ThetaDefect.exp_eq_exp_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:17:46.570705+00:00
-- url     : https://prove2.me/submissions/4211c051-71ad-4766-be84-3513601eb493

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_db.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFactorHolomorphicSolution

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.ThetaDefect
namespace GlobalTheory.ThetaDefect
theorem _root_.solution {a b : ℂ}
    (h : Complex.exp (2 * π * Complex.I * a) = Complex.exp (2 * π * Complex.I * b)) :
    ∃ k : ℤ, a - b = k := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  have h2 : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  apply mul_left_cancel₀ h2
  linear_combination hn
end GlobalTheory.ThetaDefect
