-- Prove2me | solution 1 for GlobalTheory.KapBound.iterate_pderiv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:21:27.889797+00:00
-- url     : https://prove2.me/submissions/1db8617e-1308-44b8-9284-15991c5b8d8b

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_2f.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaFormulaHookSchurStatement
import Definitions.hex_a5.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookTranslationInvariantStatement
import Definitions.hex_d8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookQuotientCoefficientBoundStatement
import Definitions.hex_da.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivativeHomogeneousBoundStatement
import Definitions.hex_96.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeDerivativeRatioBoundStatement
import Definitions.hex_23.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaHookBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.KapBound
namespace GlobalTheory.KapBound
theorem _root_.solution {σ : Type} (i : σ) (n : ℕ) (P Q : MvPolynomial σ ℝ) :
    (pderiv i)^[n] (P * Q) = ∑ ij ∈ antidiagonal n,
      (n.choose ij.1 : MvPolynomial σ ℝ) * ((pderiv i)^[ij.1] P * (pderiv i)^[ij.2] Q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_antidiagonal_choose_succ_mul
      (fun a b => (pderiv i)^[a] P * (pderiv i)^[b] Q) n, Function.iterate_succ_apply', ih, map_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij hij => ?_
    have h : n.choose ij.2 = n.choose ij.1 := by
      rw [← mem_antidiagonal.mp hij, Nat.choose_symm_add]
    rw [h, Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [Derivation.leibniz, Derivation.map_natCast, smul_eq_mul]
    ring
end GlobalTheory.KapBound
