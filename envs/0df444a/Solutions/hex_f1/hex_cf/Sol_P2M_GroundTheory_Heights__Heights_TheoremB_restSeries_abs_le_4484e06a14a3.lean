-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_restSeries_abs_le_4484e06a14a3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T20:42:06.639659+00:00
-- url     : https://prove2.me/submissions/c2a8c7df-34ff-425b-8251-bc6f017776fd

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_e7.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PRestPBound
import Theorems.hex_46.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_restCoeffBound_nonneg_98b6c1076d4c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset Filter Topology
namespace GroundTheory.Heights₂.Heights.TheoremB
theorem _root_.solution (d : IndexData) (p : ℕ) (hp : 1 ≤ p) (φ : Equiv.Perm (Emb d))
    (Q : ℕ → Fin d.f → XPoly d) (τ : Fin d.f) (k : ℕ) (hk : 2 ≤ k) (n : ℕ) :
    |restSeries d p φ Q τ k n| ≤ restCoeffBound d Q τ k * ((p : ℝ) ^ 2)⁻¹ ^ (n + 1) := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hpos : (0 : ℝ) < p := by linarith
  calc |restSeries d p φ Q τ k n|
      = |((((k : ℚ) * intFl d (liePowerSum d (k - 1) ((φ ^ (n + 1)) (τ, false)) * Q k τ) : ℚ) : ℝ))| *
          ((p : ℝ) ^ ((n + 1) * k))⁻¹ := by
        unfold restSeries
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((p : ℝ) ^ ((n + 1) * k))⁻¹), mul_comm]
    _ ≤ restCoeffBound d Q τ k * ((p : ℝ) ^ 2)⁻¹ ^ (n + 1) := by
        apply mul_le_mul
        · unfold restCoeffBound
          exact Finset.single_le_sum
            (f := fun e : Emb d => |((((k : ℚ) * intFl d (liePowerSum d (k - 1) e * Q k τ) : ℚ) : ℝ))|)
            (fun e _ => abs_nonneg _) (mem_univ ((φ ^ (n + 1)) (τ, false)))
        · rw [inv_pow, ← pow_mul]
          apply inv_anti₀ (by positivity)
          apply pow_le_pow_right₀ hp'
          rw [mul_comm]
          exact Nat.mul_le_mul_left _ hk
        · positivity
        · exact restCoeffBound_nonneg d Q τ k
end GroundTheory.Heights₂.Heights.TheoremB
