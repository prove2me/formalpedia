-- Prove2me | solution 1 for GlobalTheory.WeightApprox.continuous_comp_of_filtered_continuity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:29:44.876991+00:00
-- url     : https://prove2.me/submissions/f58bd51f-1e65-473a-84e2-5f3ca111eeec

import Mathlib
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_c6.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoIntegralWeightsApproxReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly Formalism.DegreeFormula Filter Topology
open GlobalTheory GlobalTheory.WeightApprox
namespace GlobalTheory.WeightApprox
theorem _root_.solution {ι : Type} [Fintype ι] {N : ℕ} (Φ : Pol ι N →ₗ[ℝ] ℝ) (d : ℕ) :
    ∀ Q : Pol ι N, Continuous (fun lam : ι → Fin N → ℝ => Φ (linRoot lam ^ d * Q)) := by
  induction d with
  | zero => intro Q; simp only [pow_zero, one_mul]; exact continuous_const
  | succ d ih =>
    intro Q
    have key : ∀ lam : ι → Fin N → ℝ, Φ (linRoot lam ^ (d + 1) * Q) =
        -∑ x : ι × Fin N, lam x.1 x.2 * Φ (linRoot lam ^ d * (X x * Q)) := by
      intro lam
      have hL : ∀ R : Pol ι N, linRoot lam * R = -∑ x : ι × Fin N, C (lam x.1 x.2) * (X x * R) := by
        intro R
        unfold linRoot
        rw [neg_mul, Finset.sum_mul]
        simp only [mul_assoc]
      have : linRoot lam ^ (d + 1) * Q =
          -∑ x : ι × Fin N, C (lam x.1 x.2) * (linRoot lam ^ d * (X x * Q)) := by
        rw [pow_succ', mul_assoc, hL]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        ring
      rw [this, map_neg, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [C_mul', map_smul, smul_eq_mul]
    simp_rw [key]
    refine Continuous.neg (continuous_finset_sum _ fun x _ => ?_)
    have hc : Continuous fun lam : ι → Fin N → ℝ => lam x.1 x.2 := by fun_prop
    exact hc.mul (ih (X x * Q))
end GlobalTheory.WeightApprox
