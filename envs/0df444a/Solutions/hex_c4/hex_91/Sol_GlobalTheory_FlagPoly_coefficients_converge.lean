-- Prove2me | solution 1 for GlobalTheory.FlagPoly.coefficients_converge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:47:39.76773+00:00
-- url     : https://prove2.me/submissions/e99681f8-72ab-4cd5-bb0d-ff66c2b74222

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_8b.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftFunctionalPowerSumStatement
import Definitions.hex_c5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClassDegreeOneStatement
import Definitions.hex_14.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitsOfShiftFunctionals
import Theorems.hex_4a.hex_7a.Thm_P2M_GlobalTheory_FlagPoly_pSum_isHomogeneous__eab6edf4ff5b
import Theorems.hex_ab.hex_53.Thm_P2M_GlobalTheory_FlagPoly_pLow_isHomogeneous__a2a6980ccbb6
import Theorems.hex_d3.hex_55.Thm_GlobalTheory_T_exists_class_degree_one
import Theorems.hex_31.hex_8e.Thm_GlobalTheory_T_shift_functional_power_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly
namespace GlobalTheory.FlagPoly
theorem _root_.solution (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) [Nonempty ι] (j : ℕ)
    (a b : ℕ → ℝ) (hj : 1 ≤ j) (hjN : j < N)
    (h : ∀ F : Pol ι N, F.IsHomogeneous (dimFl ι N + 1) → ∃ L : ℝ,
      Filter.Tendsto (fun B => a B * (∑ τ, shF j τ F) + b B * (∑ τ, totF τ F)) Filter.atTop (nhds L)) :
    ∃ A b₀ : ℝ, Filter.Tendsto a Filter.atTop (nhds A) ∧ Filter.Tendsto b Filter.atTop (nhds b₀) := by
  obtain ⟨σ⟩ := ‹Nonempty ι›
  obtain ⟨Q, hQ, hQ1⟩ := GlobalTheory.T.exists_class_degree_one ι N j σ hj hjN
  have hd : 1 ≤ dimFl ι N := by
    have h1 : 1 ≤ Fintype.card ι := Fintype.card_pos
    have h2 : 1 ≤ N * (N - 1) / 2 := by
      have : 2 * 1 ≤ N * (N - 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    unfold dimFl
    exact Nat.mul_pos h1 h2
  have hF2 : (pSum σ 2 * Q).IsHomogeneous (dimFl ι N + 1) := by
    have := (pSum_isHomogeneous' (N := N) σ 2).mul hQ
    rwa [show 2 + (dimFl ι N - 1) = dimFl ι N + 1 by omega] at this
  have hF1 : (pSum σ 1 * (pLow j σ 1 * Q)).IsHomogeneous (dimFl ι N + 1) := by
    have := (pSum_isHomogeneous' (N := N) σ 1).mul ((pLow_isHomogeneous' (N := N) j σ 1).mul hQ)
    rwa [show 1 + (1 + (dimFl ι N - 1)) = dimFl ι N + 1 by omega] at this
  have s2 : ∑ τ, shF j τ (pSum σ 2 * Q) = 2 := by
    rw [Finset.sum_eq_single σ]
    · rw [(GlobalTheory.T.shift_functional_power_sum ι N j 2 Q σ σ (by norm_num)).1, if_pos rfl]
      norm_num [hQ1]
    · intro τ _ hτ
      rw [(GlobalTheory.T.shift_functional_power_sum ι N j 2 Q τ σ (by norm_num)).1, if_neg hτ]
    · simp
  have t2 : ∑ τ, totF τ (pSum σ 2 * Q) = 0 := by
    refine Finset.sum_eq_zero fun τ _ => ?_
    rw [(GlobalTheory.T.shift_functional_power_sum ι N j 2 Q τ σ (by norm_num)).2, if_neg (by simp)]
  have t1 : ∑ τ, totF τ (pSum σ 1 * (pLow j σ 1 * Q)) = N := by
    rw [Finset.sum_eq_single σ]
    · rw [(GlobalTheory.T.shift_functional_power_sum ι N j 1 _ σ σ le_rfl).2, if_pos ⟨rfl, rfl⟩, hQ1, mul_one]
    · intro τ _ hτ
      rw [(GlobalTheory.T.shift_functional_power_sum ι N j 1 _ τ σ le_rfl).2, if_neg (fun h => hτ h.1)]
    · simp
  obtain ⟨L2, hL2⟩ := h _ hF2
  obtain ⟨L1, hL1⟩ := h _ hF1
  rw [s2, t2] at hL2
  rw [t1] at hL1
  set s := ∑ τ, shF j τ (pSum σ 1 * (pLow j σ 1 * Q))
  have ha : Filter.Tendsto a Filter.atTop (nhds (L2 / 2)) :=
    (hL2.div_const 2).congr fun B => by ring
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  refine ⟨_, (L1 - L2 / 2 * s) / N, ha, ?_⟩
  refine ((hL1.sub (ha.mul_const s)).div_const (N : ℝ)).congr fun B => ?_
  field_simp
  ring
end GlobalTheory.FlagPoly
