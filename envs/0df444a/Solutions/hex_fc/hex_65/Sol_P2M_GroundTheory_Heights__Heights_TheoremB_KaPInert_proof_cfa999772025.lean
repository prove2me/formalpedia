-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_KaPInert_proof_cfa999772025
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:26:52.367059+00:00
-- url     : https://prove2.me/submissions/129f8094-38a0-4c17-a80b-133faaa7fa0f

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_59.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PKaPInert
import Theorems.hex_8d.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_rankLie_inert_pow_58c182ac7ab9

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
open Finset
namespace GroundTheory.Heights₂.Heights.TheoremB
namespace KaPInert
theorem _root_.solution : KaPInert.Statement := by
  intro d p φ hp hφ hi τ
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  set r : ℝ := ((p : ℝ) ^ 2)⁻¹ with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
  set a : ℝ := ((d.N - d.j : ℕ) : ℝ)
  set t : ℕ → ℝ := fun n => ((p : ℝ) ^ (n + 1))⁻¹ * (rankLie d ((φ ^ (n + 1)) (τ, false)) : ℝ)
  have heven : ∀ k, t (2 * k) = (a / p) * r ^ k := by
    intro k
    simp only [t, rankLie_inert_pow hφ hi, hr, a]
    have : ¬ Odd (2 * k) := by simp
    rw [if_neg this, inv_pow, ← pow_mul, pow_succ]
    field_simp
  have hodd : ∀ k, t (2 * k + 1) = ((d.j : ℝ) / p ^ 2) * r ^ k := by
    intro k
    simp only [t, rankLie_inert_pow hφ hi, hr]
    have : Odd (2 * k + 1) := odd_two_mul_add_one k
    rw [if_pos this, inv_pow, ← pow_mul, show 2 * k + 1 + 1 = 2 * k + 2 by ring, pow_add]
    field_simp
  have hg : Summable (fun k : ℕ => r ^ k) := summable_geometric_of_lt_one hr0 hr1
  have hse : Summable (fun k => t (2 * k)) := by
    simp_rw [heven]; exact hg.mul_left _
  have hso : Summable (fun k => t (2 * k + 1)) := by
    simp_rw [hodd]; exact hg.mul_left _
  have hsum : kaP d p φ τ = ∑' k, t (2 * k) + ∑' k, t (2 * k + 1) :=
    (tsum_even_add_odd hse hso).symm
  rw [hsum]
  simp_rw [heven, hodd]
  rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, hr]
  have hp2 : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hp2' : (1 : ℝ) - ((p : ℝ) ^ 2)⁻¹ = ((p : ℝ) ^ 2 - 1) / (p : ℝ) ^ 2 := by
    field_simp
  rw [hp2']
  field_simp
end KaPInert
end GroundTheory.Heights₂.Heights.TheoremB
