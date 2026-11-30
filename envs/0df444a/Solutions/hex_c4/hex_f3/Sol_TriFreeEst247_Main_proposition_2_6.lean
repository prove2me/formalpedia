-- Prove2me | solution 1 for TriFreeEst247.Main.proposition_2_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:15:31.119274+00:00
-- url     : https://prove2.me/submissions/6bbcaaaf-fbf6-4e65-a0ec-83a59329e66a

import Mathlib
import Theorems.hex_c6.hex_a6.Thm_TriFreeEst247_Aux_tester_from_removal
import Theorems.hex_13.hex_1f.Thm_TriFreeEst247_Aux_removal_from_tester
import Theorems.hex_17.hex_e8.Thm_TriFreeEst247_Aux_exists_far_graph

open scoped ENNReal

namespace TriFreeEst247.FHP26
open TriFreeEst247.Main

lemma map_decide_eq {q : PMF Bool} (b : Bool) :
    (q.map (fun a => decide (a = b))) true = q b := by
  rw [PMF.map_apply, tsum_fintype]
  cases b <;> simp

lemma outputProb_eq {ι κ : Type} (A : QAlgorithms.RandDecisionTree ι κ Bool) (o : ι → κ) (b : Bool) :
    outputProb A o (· = b) = (A.map (fun t => t.eval o)) b := by
  unfold outputProb
  convert map_decide_eq b

lemma leaf_of_zero {ι κ α : Type} (t : QAlgorithms.DecisionTree ι κ α) (h : t.MakesAtMost 0)
    (o1 o2 : ι → κ) (hne : Nonempty (ι → κ)) : t.eval o1 = t.eval o2 := by
  cases t with
  | leaf a => rfl
  | node i next =>
    exfalso
    have := h o1
    simp [QAlgorithms.DecisionTree.queries] at this

lemma map_eval_indep {ι κ : Type} (A : QAlgorithms.RandDecisionTree ι κ Bool)
    (hA : QAlgorithms.RandMakesAtMost A 0) (o1 o2 : ι → κ) :
    A.map (fun t => t.eval o1) = A.map (fun t => t.eval o2) := by
  ext b
  rw [PMF.map_apply, PMF.map_apply]
  congr 1; funext t
  by_cases ht : t ∈ A.support
  · rw [leaf_of_zero t (hA t ht) o1 o2 ⟨o1⟩]
  · rw [PMF.mem_support_iff, not_not] at ht
    simp [ht]

lemma no_zero_tester (ε : ℝ) (hε : ε < 1 / 4) (A : GraphAlgorithm Bool)
    (hA : hasQueryBound A 0) (hT : isTester ε A) : False := by
  obtain ⟨n, hn, G, hG⟩ := TriFreeEst247.Aux.exists_far_graph ε hε
  have h1 := (hT n hn ⊥).1 (SimpleGraph.cliqueFree_bot (by norm_num))
  have h2 := (hT n hn G).2 hG
  rw [outputProb_eq] at h1 h2
  rw [map_eval_indep (A n) (hA n) (graphOracle ⊥) (graphOracle G)] at h1
  set q := (A n).map (fun t => t.eval (graphOracle G))
  have hsum : q false + q true = 1 := by
    have := q.tsum_coe
    rwa [tsum_fintype, Fintype.sum_bool, add_comm] at this
  have : (2 / 3 : ℝ≥0∞) + 2 / 3 ≤ 1 := hsum ▸ add_le_add h2 h1
  have h43 : (2 / 3 : ℝ≥0∞) + 2 / 3 = 4 / 3 := by
    rw [ENNReal.div_add_div_same]; norm_num
  rw [h43, ENNReal.div_le_iff (by norm_num) (by norm_num)] at this
  norm_num at this

end TriFreeEst247.FHP26

open TriFreeEst247.Main TriFreeEst247.FHP26 in
theorem solution :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
      ENNReal.ofReal c * (testingComplexity ε).toENNReal ≤ removalParameter ε ∧
      removalParameter ε ≤ ENNReal.ofReal C * (testingComplexity ε).toENNReal^6 := by
  obtain ⟨C0, hC0, hrem⟩ := TriFreeEst247.Aux.removal_from_tester
  refine ⟨1 / 6, 64 * C0, by norm_num, by positivity, fun ε hε hε4 => ⟨?_, ?_⟩⟩
  · unfold removalParameter
    apply le_sInf
    rintro _ ⟨R, hR, rfl⟩
    have h := TriFreeEst247.Aux.tester_from_removal ε R hε hR
    calc ENNReal.ofReal (1 / 6) * (testingComplexity ε).toENNReal
        ≤ ENNReal.ofReal (1 / 6) * ENNReal.ofReal (6 * R) := by gcongr
      _ = ENNReal.ofReal R := by
        rw [← ENNReal.ofReal_mul (by norm_num)]; ring_nf
  · cases hT : testingComplexity ε with
    | top =>
      simp only [ENat.toENNReal_top]
      rw [ENNReal.top_pow (by norm_num), ENNReal.mul_top (by simp; positivity)]
      exact le_top
    | coe k =>
      have hmem : testingComplexity ε ∈ {q : ℕ∞ | ∃ k : ℕ, q = (k : ℕ∞) ∧
          ∃ A : GraphAlgorithm Bool, hasQueryBound A k ∧ isTester ε A} := by
        unfold testingComplexity
        apply csInf_mem
        by_contra hne
        rw [Set.not_nonempty_iff_eq_empty] at hne
        unfold testingComplexity at hT
        rw [hne, sInf_empty] at hT
        exact ENat.top_ne_natCast k hT
      obtain ⟨k', hk', A, hAq, hAT⟩ := hmem
      rw [hT] at hk'
      have hkk : k = k' := by exact_mod_cast hk'
      subst hkk
      have hk1 : 1 ≤ k := by
        by_contra h0
        have : k = 0 := by omega
        subst this
        exact no_zero_tester ε hε4 A hAq hAT
      have hR := hrem ε hε k A hAq hAT
      have hle : removalParameter ε ≤ ENNReal.ofReal (C0 * ((k : ℝ) + 1) ^ 6) := by
        unfold removalParameter
        exact sInf_le ⟨_, hR, rfl⟩
      refine hle.trans ?_
      rw [ENat.toENNReal_coe]
      have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have hb : C0 * ((k : ℝ) + 1) ^ 6 ≤ 64 * C0 * (k : ℝ) ^ 6 := by
        have : ((k : ℝ) + 1) ^ 6 ≤ (2 * (k : ℝ)) ^ 6 := by
          gcongr; linarith
        nlinarith [pow_pos (show (0:ℝ) < k by linarith) 6]
      calc ENNReal.ofReal (C0 * ((k : ℝ) + 1) ^ 6) ≤ ENNReal.ofReal (64 * C0 * (k : ℝ) ^ 6) :=
            ENNReal.ofReal_le_ofReal hb
        _ = ENNReal.ofReal (64 * C0) * (k : ℝ≥0∞) ^ 6 := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
            ENNReal.ofReal_natCast]
