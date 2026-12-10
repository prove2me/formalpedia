-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.nb_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T05:44:33.59671+00:00
-- url     : https://prove2.me/submissions/75e7d0b4-3400-43d1-babe-5acae4045cc2

import Definitions.hex_8a.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_SlackBoundJoint
import Definitions.hex_df.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LeOfOneLeMul
import Theorems.hex_9c.hex_78.Thm_Formalism_MainNotions_Proposition5Numerics_le_sq_of_one_le
import Theorems.hex_8a.hex_88.Thm_Formalism_MainNotions_Pf14_hyps_basic
import Theorems.hex_c1.hex_74.Thm_Formalism_MainNotions_Proposition5Numerics_factor_le_product_seven


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution {C : ℝ} (hC1 : 1 ≤ C) {p n' m r : ℕ} {TT : Finset (Fin n')} {L₁ L₂ : ℕ} {de h x : ℝ}
    {lam0 : Fin n' → Fin (m + 1) → ℤ} {aT bT : Fin n' → ℤ} {a Y : ℝ} {cpp c0 Dp cStar : ℕ}
    (H : Hyps C p n' m r TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar) : NB p m r TT.card a := by
  have hB := hyps_basic hC1 H
  obtain ⟨h1, h2, _, _, _, _, _, _, _, _, h11, h12⟩ := H
  have hr1 : 1 ≤ r := by omega
  have ha2 := hB.two_le_a
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have hp1' : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hk7 : (7 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
    have := hB.m_ge
    exact_mod_cast (by omega : 7 ≤ m + 1)
  have hk1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by linarith
  have hN1 : (1 : ℝ) ≤ (TT.card : ℝ) := by exact_mod_cast hB.N_pos
  have hrr : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hG1 : goodG' r de h x ≠ 0 := by
    have := hB.one_le_depth_alt
    have := hB.depth_le_good_exponent
    omega
  have hQ1 : (1 : ℝ) ≤ (p : ℝ) ^ goodG' r de h x := one_le_pow₀ hp1
  have hcc : (1 : ℝ) ≤ (cStar : ℝ) + ((r : ℝ) * TT.card * c0 + 2 * r * n' * cpp) := by
    have h8' : (1 : ℝ) ≤ (cStar : ℝ) := by exact_mod_cast (by omega : 1 ≤ cStar)
    have : (0 : ℝ) ≤ (r : ℝ) * TT.card * c0 + 2 * r * n' * cpp := by positivity
    linarith
  obtain ⟨z1, z2, z3⟩ := factor_le_product_seven C (((m + 1 : ℕ) : ℝ) ^ 3) ((r : ℝ) ^ 2) (TT.card : ℝ)
    (((p : ℝ) ^ goodG' r de h x) ^ 5) ((cStar : ℝ) + ((r : ℝ) * TT.card * c0 + 2 * r * n' * cpp)) Y hC1
    (one_le_pow₀ hk1) (one_le_pow₀ hrr) hN1 (one_le_pow₀ hQ1) hcc (by linarith [hB.two_le_Y])
  have z1' := le_trans z1 h12
  have z2' := le_trans z2 h12
  have z3' := le_trans z3 h12
  clear z1 z2 z3 h12
  have h4N : 4 * (TT.card : ℝ) ≤ a := by
    have e : (7 : ℝ) ^ 3 ≤ ((m + 1 : ℕ) : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hk7 3
    have : 4 * (TT.card : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 3 * (TT.card : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hra : (r : ℝ) ≤ a := le_trans (le_sq_of_one_le _ hrr) z2'
  have hpa : (p : ℝ) ≤ a := by
    have e1 : (p : ℝ) ≤ (p : ℝ) ^ goodG' r de h x := le_self_pow₀ hp1 hG1
    have e2 : (p : ℝ) ^ goodG' r de h x ≤ ((p : ℝ) ^ goodG' r de h x) ^ 5 := le_self_pow₀ hQ1 (by norm_num)
    linarith
  have hℓ1 : (1 : ℝ) ≤ Real.logb p a := by
    have := Real.logb_le_logb_of_le hp1' (by linarith) hpa
    rwa [Real.logb_self_eq_one hp1'] at this
  exact ⟨ha2, hpa, h4N, hra, hℓ1,
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1 (one_le_pow₀ hk1)) hℓ1⟩
end Formalism.MainNotions.Proposition5Numerics
