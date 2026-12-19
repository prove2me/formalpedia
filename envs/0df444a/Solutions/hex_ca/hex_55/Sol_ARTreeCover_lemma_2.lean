-- Prove2me | solution 1 for ARTreeCover.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:11:55.524057+00:00
-- url     : https://prove2.me/submissions/bc1384fc-d728-447b-9bea-de700876dabe

import Mathlib
import Definitions.hex_fa.hex_64.Def_ARTreeCover_WGraph
import Definitions.hex_e0.hex_2c.Def_ARTreeCover_logL
import Definitions.hex_64.hex_16.Def_ARTreeCover_IsPairwiseCover
import Definitions.hex_72.hex_9f.Def_ARTreeCover_IsProbabilisticDecomp

open scoped ENNReal
open ARTreeCover

private theorem hit_step {Ω ι : Type} [Fintype Ω] (D : PMF Ω) (E : ι → Set Ω)
    (p : ℝ) (hp : 0 < p) (hE : ∀ i, ENNReal.ofReal p ≤ D.toOuterMeasure (E i))
    (J : Finset ι) :
    ∃ x ∈ D.support, ∃ K : Finset ι, (K.card : ℝ) ≤ (1 - p) * J.card ∧
      ∀ i ∈ J, x ∉ E i → i ∈ K := by
  classical
  let hits := fun x => J.filter fun i => x ∈ E i
  let S := Finset.univ.filter fun x => x ∈ D.support
  have hS : S.Nonempty := by
    obtain ⟨x, hx⟩ := D.support_nonempty
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  obtain ⟨x, hx, hmax⟩ := S.exists_max_image (fun y => (hits y).card) hS
  have hsum : ∑ y, (D y).toReal = 1 := by
    have ht := D.tsum_coe
    rw [tsum_fintype] at ht
    rw [← ENNReal.toReal_sum (fun y _ => D.apply_ne_top y), ht, ENNReal.toReal_one]
  have hprob : ∀ i, p ≤ ∑ y, if y ∈ E i then (D y).toReal else 0 := by
    intro i
    have h := hE i
    rw [D.toOuterMeasure_apply_fintype] at h
    have hn : ∀ y ∈ Finset.univ, (E i).indicator D y ≠ ∞ := by
      intro y _
      by_cases hy : y ∈ E i <;> simp [hy, D.apply_ne_top y]
    have hh := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hn) h
    rw [ENNReal.toReal_ofReal hp.le, ENNReal.toReal_sum hn] at hh
    simpa [Set.indicator_apply, apply_ite ENNReal.toReal] using hh
  have hcover : (J.card : ℝ) * p ≤ (hits x).card := by
    calc
      (J.card : ℝ) * p = ∑ _i ∈ J, p := by simp
      _ ≤ ∑ i ∈ J, ∑ y, if y ∈ E i then (D y).toReal else 0 :=
        Finset.sum_le_sum fun i _ => hprob i
      _ = ∑ y, (hits y).card * (D y).toReal := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => by rw [← Finset.sum_filter]; simp [hits]
      _ ≤ ∑ y, (hits x).card * (D y).toReal := by
        apply Finset.sum_le_sum
        intro y hy
        by_cases hs : y ∈ D.support
        · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hmax y
            (Finset.mem_filter.mpr ⟨hy, hs⟩))) ENNReal.toReal_nonneg
        · simp only [D.mem_support_iff, not_not] at hs
          simp [hs]
      _ = (hits x).card := by rw [← Finset.mul_sum, hsum, mul_one]
  refine ⟨x, (Finset.mem_filter.mp hx).2, J.filter (fun i => x ∉ E i), ?_,
    fun _ hi hn => Finset.mem_filter.mpr ⟨hi, hn⟩⟩
  have hcard := Finset.card_filter_add_card_filter_not (s := J) (fun i => x ∈ E i)
  unfold hits at hcover
  have heq := congrArg Nat.cast (α := ℕ) (β := ℝ) hcard
  rw [Nat.cast_add] at heq
  linarith

private theorem greedy {Ω ι : Type} [Fintype Ω] (D : PMF Ω) (E : ι → Set Ω)
    (p : ℝ) (hp : 0 < p) (hE : ∀ i, ENNReal.ofReal p ≤ D.toOuterMeasure (E i))
    (s : ℕ) (J : Finset ι) (h : (J.card : ℝ) * Real.exp (-p * s) < 1) :
    ∃ f : Fin s → Ω, (∀ j, f j ∈ D.support) ∧ ∀ i ∈ J, ∃ j, f j ∈ E i := by
  classical
  induction s generalizing J with
  | zero =>
    have hJ : J.card < 1 := by simpa using h
    have hem := Finset.card_eq_zero.mp (show J.card = 0 by omega)
    exact ⟨Fin.elim0, fun j => j.elim0, by simp [hem]⟩
  | succ s ih =>
    obtain ⟨x, hx, K, hk, hK⟩ := hit_step D E p hp hE J
    have small : (K.card : ℝ) * Real.exp (-p * s) < 1 := by
      rw [Nat.cast_succ, mul_add, mul_one, Real.exp_add] at h
      have hle : (1 - p) ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
      have hl := hk.trans (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))
      exact (mul_le_mul_of_nonneg_right hl (Real.exp_pos (-p * s)).le).trans_lt (by
        linarith only [h])
    obtain ⟨f, hf, hh⟩ := ih K small
    refine ⟨Fin.cons x f, ?_, ?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => simpa using hx
      | succ j => simpa using hf j
    · intro i hi
      by_cases hxi : x ∈ E i
      · exact ⟨0, by simpa using hxi⟩
      obtain ⟨j, hj⟩ := hh i (hK i hi hxi)
      exact ⟨j.succ, by simpa using hj⟩

private theorem exp_bound {n s : ℕ} {p : ℝ} (hp : 0 < p) (hs : 3 * logL n / p ≤ s) :
    (n : ℝ) ^ 2 * Real.exp (-p * s) < 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · norm_num
  have hn : 0 < (n : ℝ) := by positivity
  have hl : 1 ≤ logL n := le_max_left _ _
  have hlog : Real.log n ≤ logL n := by
    have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hb : Real.log n / Real.log 2 ≤ logL n := le_max_right _ _
    have hm : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    exact ((div_le_iff₀ h₂).mp hb).trans (mul_le_of_le_one_right (by linarith) hm)
  rw [← Real.exp_log (pow_pos hn 2), ← Real.exp_add, Real.exp_lt_one_iff, Real.log_pow]
  push_cast
  linarith [(div_le_iff₀ hp).mp hs]

theorem solution :
    ∃ C : ℝ, 0 < C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : WGraph V) (strong : Bool) (Δ α p : ℝ)
        (D : PMF (Finpartition (Finset.univ : Finset V))),
        0 < Δ → 0 < α → 0 < p → p ≤ 1 →
        IsProbabilisticDecomp G strong Δ α p D →
        ∃ s : ℕ, (s : ℝ) ≤ C * logL (Fintype.card V) / p ∧
          ∃ Pi : Fin s → Finpartition (Finset.univ : Finset V),
            IsPairwiseCover G strong Δ α Pi ∧
            (IsPaddedDecomp G strong Δ α p D → IsNeighborhoodCover G strong Δ α Pi) := by
  classical
  refine ⟨4, by norm_num, ?_⟩
  intro V _ _ G strong Δ α p D _ _ hp hp₁ hD
  let n := Fintype.card V
  let s := ⌈3 * logL n / p⌉₊
  have hl : 1 ≤ logL n := le_max_left _ _
  have hs : (s : ℝ) ≤ 4 * logL n / p := by
    refine (Nat.ceil_lt_add_one (show 0 ≤ 3 * logL n / p from div_nonneg (by linarith) hp.le)).le.trans ?_
    field_simp
    linarith
  let padded := IsPaddedDecomp G strong Δ α p D
  let E : V × V → Set (Finpartition (Finset.univ : Finset V)) := fun u =>
    if padded then {P | ∃ C ∈ P.parts, ∀ v, G.dist u.1 v ≤ ENNReal.ofReal Δ → v ∈ C}
    else {P | G.dist u.1 u.2 ≤ ENNReal.ofReal Δ → ∃ C ∈ P.parts, u.1 ∈ C ∧ u.2 ∈ C}
  have hE : ∀ u, ENNReal.ofReal p ≤ D.toOuterMeasure (E u) := by
    intro u
    unfold E
    split
    next h => exact h.2 u.1
    next =>
      by_cases h : G.dist u.1 u.2 ≤ ENNReal.ofReal Δ
      · simpa [h] using hD.2 u.1 u.2 h
      · simp only [h, false_implies, Set.ofPred_true]
        rw [(D.toOuterMeasure_apply_eq_one_iff _).mpr (Set.subset_univ _)]
        exact ENNReal.ofReal_le_one.mpr hp₁
  obtain ⟨f, hf, hcov⟩ := greedy D E p hp hE s Finset.univ (by
    rw [Finset.card_univ, Fintype.card_prod, Nat.cast_mul, ← sq]
    exact exp_bound hp (Nat.le_ceil _))
  have hrad : LayeredRadiusLE G strong f (α * Δ) := fun i => hD.1 _ (hf i)
  have hnb : padded → IsNeighborhoodCover G strong Δ α f := by
    intro h
    refine ⟨hrad, fun u => ?_⟩
    obtain ⟨i, hi⟩ := hcov (u, u) (Finset.mem_univ _)
    exact ⟨i, by simpa [E, h] using hi⟩
  refine ⟨s, hs, f, ⟨hrad, ?_⟩, hnb⟩
  intro u v huv
  by_cases h : padded
  · obtain ⟨i, C, hC, hmem⟩ := (hnb h).2 u
    exact ⟨i, C, hC, hmem u (iInf_le_of_le SimpleGraph.Walk.nil (by simp [WGraph.walkWeight])), hmem v huv⟩
  · obtain ⟨i, hi⟩ := hcov (u, v) (Finset.mem_univ _)
    exact ⟨i, by simpa [E, h, huv] using hi⟩
