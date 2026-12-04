-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.ER.bound_aux
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T18:14:51.710799+00:00
-- url     : https://prove2.me/submissions/51b20192-4b4f-42da-a070-553f9ff50c6b

import Definitions.hex_5b.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutMP2
import Definitions.hex_b3.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftCapelliOperators
import Definitions.hex_54.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliWordSumExpansion
import Definitions.hex_fc.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BXiAsm
import Definitions.hex_60.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SlicesFiniteRegularityBuilt
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
import Definitions.hex_cb.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutER
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8a.hex_9f.Thm_Formalism_FourierDecayAlt_P_RuleGD_fc
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.ER
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP.ER
theorem _root_.solution (r k N Ntop : ℕ) (A₀ : ℝ) (hN : N ≤ Ntop)
    (hA0 : 100 * ((r : ℝ) + 1) ^ 4 * ((Ntop : ℝ) * (2 * (r : ℝ) + k + 1) ^ 2 + (2 * (r : ℝ) + k + 1) ^ 3) ≤ A₀) :
    B.AB k r + 2 * ((r : ℝ) + 1) * ((N * (2 * r + k + 1) + (2 * r + k + 1 + 5) : ℕ) : ℝ) ≤ A₀ := by
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hNN : (N : ℝ) ≤ Ntop := by exact_mod_cast hN
  have hT0 : (0 : ℝ) ≤ Ntop := Nat.cast_nonneg Ntop
  have hcast : ((N * (2 * r + k + 1) + (2 * r + k + 1 + 5) : ℕ) : ℝ) =
      (N : ℝ) * (2 * (r : ℝ) + k + 1) + (2 * (r : ℝ) + k + 1) + 5 := by push_cast; ring
  rw [hcast]
  unfold B.AB
  generalize hRd : (r : ℝ) + 1 = R at hA0 ⊢
  generalize hnd : 2 * (r : ℝ) + k + 1 = n at hA0 ⊢
  have hR : 1 ≤ R := by rw [← hRd]; linarith
  have hn : 1 ≤ n := by rw [← hnd]; linarith
  have hkr : (k : ℝ) + r ≤ n := by rw [← hnd]; linarith
  have hR0 : 0 ≤ R := by linarith
  have hn0 : 0 ≤ n := by linarith
  have hR3 : 1 ≤ R ^ 3 := one_le_pow₀ hR
  have hn2 : 1 ≤ n ^ 2 := one_le_pow₀ hn
  have hn3' : 1 ≤ n ^ 3 := one_le_pow₀ hn
  have hR4 : R ≤ R ^ 4 := by
    have h := mul_le_mul_of_nonneg_left hR3 hR0
    have e : R ^ 4 = R * R ^ 3 := by ring
    rw [e]; linarith
  have hn3 : n ≤ n ^ 3 := by
    have h := mul_le_mul_of_nonneg_left hn2 hn0
    have e : n ^ 3 = n * n ^ 2 := by ring
    rw [e]; linarith
  have hnn2 : n ≤ n ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hn hn0
    have e : n ^ 2 = n * n := by ring
    rw [e]; linarith
  have hX0 : 0 ≤ (Ntop : ℝ) * n ^ 2 + n ^ 3 := by positivity
  have fa : R * ((k : ℝ) + r) ≤ R * n := mul_le_mul_of_nonneg_left hkr hR0
  have fN : (N : ℝ) * n ≤ (Ntop : ℝ) * n ^ 2 :=
    (mul_le_mul_of_nonneg_right hNN hn0).trans (mul_le_mul_of_nonneg_left hnn2 hT0)
  have fb : R * ((N : ℝ) * n) ≤ R * ((Ntop : ℝ) * n ^ 2) := mul_le_mul_of_nonneg_left fN hR0
  have fc : R * n ≤ R * n ^ 3 := mul_le_mul_of_nonneg_left hn3 hR0
  have fd : R * 1 ≤ R * n ^ 3 := mul_le_mul_of_nonneg_left hn3' hR0
  have g1 : 0 ≤ R * ((Ntop : ℝ) * n ^ 2) := mul_nonneg hR0 (mul_nonneg hT0 (by positivity))
  have g2 : 0 ≤ R * n ^ 3 := mul_nonneg hR0 (by positivity)
  have hRX : R * ((Ntop : ℝ) * n ^ 2 + n ^ 3) ≤ R ^ 4 * ((Ntop : ℝ) * n ^ 2 + n ^ 3) :=
    mul_le_mul_of_nonneg_right hR4 hX0
  have e1 : 2 * ((k : ℝ) + r) * R + 1 + 2 * R * ((N : ℝ) * n + n + 5) =
      2 * (R * ((k : ℝ) + r)) + 1 + 2 * (R * ((N : ℝ) * n)) + 2 * (R * n) + 10 * (R * 1) := by ring
  have e2 : 100 * R ^ 4 * ((Ntop : ℝ) * n ^ 2 + n ^ 3) = 100 * (R ^ 4 * ((Ntop : ℝ) * n ^ 2 + n ^ 3)) := by ring
  have e3 : R * ((Ntop : ℝ) * n ^ 2 + n ^ 3) = R * ((Ntop : ℝ) * n ^ 2) + R * n ^ 3 := by ring
  rw [e1]
  rw [e2] at hA0
  rw [e3] at hRX
  linarith
end Formalism.FourierDecayAlt.P.CutMP.ER
