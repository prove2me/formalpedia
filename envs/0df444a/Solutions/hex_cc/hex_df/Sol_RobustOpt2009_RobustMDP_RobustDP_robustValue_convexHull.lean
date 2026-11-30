-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.robustValue_convexHull
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:36:01.449862+00:00
-- url     : https://prove2.me/submissions/0dd46917-918b-4b12-bb6c-70277a0e2bf7

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RDPHull
open RobustOpt2009.RobustMDP

lemma bdd_hull {n : ℕ} (S : Set (Fin n → ℝ)) (hS : S ⊆ stdSimplex ℝ (Fin n)) (v : Fin n → ℝ) :
    ∀ x ∈ convexHull ℝ S, ∑ j, x j * v j ≤ ∑ j, |v j| := by
  intro x hx
  have hx' : x ∈ stdSimplex ℝ (Fin n) :=
    (convexHull_min hS (convex_stdSimplex ℝ (Fin n))) hx
  refine Finset.sum_le_sum fun j _ => ?_
  have h0 := hx'.1 j
  have h1 : x j ≤ 1 := by
    rw [← hx'.2]; exact Finset.single_le_sum (fun i _ => hx'.1 i) (Finset.mem_univ j)
  calc x j * v j ≤ x j * |v j| := mul_le_mul_of_nonneg_left (le_abs_self _) h0
    _ ≤ 1 * |v j| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = |v j| := one_mul _

lemma sSup_hull {n : ℕ} (S : Set (Fin n → ℝ)) (hne : S.Nonempty) (hS : S ⊆ stdSimplex ℝ (Fin n))
    (v : Fin n → ℝ) :
    sSup ((fun p : Fin n → ℝ => ∑ j, p j * v j) '' convexHull ℝ S) =
      sSup ((fun p : Fin n → ℝ => ∑ j, p j * v j) '' S) := by
  set f : (Fin n → ℝ) → ℝ := fun p => ∑ j, p j * v j with hf
  have hbS : BddAbove (f '' S) := by
    refine ⟨∑ j, |v j|, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact bdd_hull S hS v p (subset_convexHull ℝ S hp)
  have hbH : BddAbove (f '' convexHull ℝ S) := by
    refine ⟨∑ j, |v j|, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact bdd_hull S hS v p hp
  have hconv : ConvexOn ℝ (convexHull ℝ S) f := by
    have hlin : f = (∑ j, (v j) • (LinearMap.proj j : (Fin n → ℝ) →ₗ[ℝ] ℝ)) := by
      funext p; simp [hf, LinearMap.sum_apply, mul_comm]
    rw [hlin]
    exact LinearMap.convexOn _ (convex_convexHull ℝ S)
  apply le_antisymm
  · apply csSup_le ((hne.mono (subset_convexHull ℝ S)).image f)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := hconv.exists_ge_of_mem_convexHull (subset_convexHull ℝ S) hx
    exact le_trans hxy (le_csSup hbS ⟨y, hy, rfl⟩)
  · apply csSup_le (hne.image f)
    rintro _ ⟨x, hx, rfl⟩
    exact le_csSup hbH ⟨x, subset_convexHull ℝ S hx, rfl⟩

lemma actionValue_hull {n m N : ℕ} (M M' : Robust.Model n m N)
    (hD : M'.toData = M.toData)
    (hrows : ∀ t i a, M'.rows t i a = convexHull ℝ (M.rows t i a))
    (t : Fin N) (i : Fin n) (a : Fin m) (v : Fin n → ℝ) :
    Robust.actionValue M' t i a v = Robust.actionValue M t i a v := by
  unfold Robust.actionValue
  have hc : M'.cost = M.cost := by
    have := congrArg Robust.Data.cost hD
    simpa using this
  rw [hc, hrows, sSup_hull _ (M.rows_nonempty t i a) (M.rows_simplex t i a)]

lemma rv_lt {n m N : ℕ} (M : Robust.Model n m N) (t : ℕ) (h : t < N) :
    Robust.robustValue M t = fun i => ⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ i a (Robust.robustValue M (t + 1)) := by
  rw [Robust.robustValue, dif_pos h]

lemma rv_ge {n m N : ℕ} (M : Robust.Model n m N) (t : ℕ) (h : ¬ t < N) :
    Robust.robustValue M t = M.terminal := by
  rw [Robust.robustValue, dif_neg h]

lemma pv_lt {n m N : ℕ} (M : Robust.Model n m N) (u : Robust.Control n m N) (t : ℕ) (h : t < N) :
    Robust.policyValue M u t = fun i => Robust.actionValue M ⟨t, h⟩ i (u ⟨t, h⟩ i) (Robust.policyValue M u (t + 1)) := by
  rw [Robust.policyValue, dif_pos h]

lemma pv_ge {n m N : ℕ} (M : Robust.Model n m N) (u : Robust.Control n m N) (t : ℕ) (h : ¬ t < N) :
    Robust.policyValue M u t = M.terminal := by
  rw [Robust.policyValue, dif_neg h]

end RDPHull

open RobustOpt2009.RobustMDP RDPHull in
theorem solution {n m N : ℕ} (M M' : Robust.Model n m N)
    (hD : M'.toData = M.toData)
    (hrows : ∀ t i a, M'.rows t i a = convexHull ℝ (M.rows t i a)) :
    (∀ t : ℕ, Robust.robustValue M' t = Robust.robustValue M t) ∧
    (∀ (u : Robust.Control n m N) (t : ℕ), Robust.policyValue M' u t = Robust.policyValue M u t) := by
  have hterm : M'.terminal = M.terminal := by
    have := congrArg Robust.Data.terminal hD
    simpa using this
  constructor
  · have key : ∀ d t, N - t ≤ d → Robust.robustValue M' t = Robust.robustValue M t := by
      intro d
      induction d with
      | zero =>
        intro t ht
        rw [rv_ge M' t (by omega), rv_ge M t (by omega), hterm]
      | succ d ih =>
        intro t ht
        by_cases hN : t < N
        · rw [rv_lt M' t hN, rv_lt M t hN, ih (t + 1) (by omega)]
          funext i
          congr 1
          funext a
          exact actionValue_hull M M' hD hrows _ _ _ _
        · rw [rv_ge M' t hN, rv_ge M t hN, hterm]
    exact fun t => key _ t le_rfl
  · intro u
    have key : ∀ d t, N - t ≤ d → Robust.policyValue M' u t = Robust.policyValue M u t := by
      intro d
      induction d with
      | zero =>
        intro t ht
        rw [pv_ge M' u t (by omega), pv_ge M u t (by omega), hterm]
      | succ d ih =>
        intro t ht
        by_cases hN : t < N
        · rw [pv_lt M' u t hN, pv_lt M u t hN, ih (t + 1) (by omega)]
          funext i
          exact actionValue_hull M M' hD hrows _ _ _ _
        · rw [pv_ge M' u t hN, pv_ge M u t hN, hterm]
    exact fun t => key _ t le_rfl
