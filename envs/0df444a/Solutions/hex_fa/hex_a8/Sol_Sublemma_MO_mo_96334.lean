-- Prove2me | solution 1 for Sublemma.MO.mo_96334
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T03:07:39.439774+00:00
-- url     : https://prove2.me/submissions/4ca94baf-e155-49b6-82c1-ff3742b01996

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Sublemma_Rem_mo_96334

set_option autoImplicit false

open Problem

open Problem

private def wt (k : ℕ) : ℕ := 60 / (k + 1)

private def scaledSum (n : ℕ) (b : Fin n → ℕ) : ℕ :=
  ∑ k : Fin n, b k * wt k.val

private def sumRange (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => sumRange f m + f m

private def countWays : ℕ → ℕ → ℕ
  | 0, target => if target = 0 then 1 else 0
  | n + 1, target =>
      sumRange (fun c => if c * wt n ≤ target then countWays n (target - c * wt n) else 0) (n + 2)

private theorem sumRange_eq (f : ℕ → ℕ) (m : ℕ) :
    sumRange f m = ∑ c ∈ Finset.range m, f c := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sumRange, Finset.sum_range_succ, ih]

private theorem wt_rat {k : ℕ} (hk : k < 6) :
    (60 : ℚ) / ((k : ℚ) + 1) = (wt k : ℚ) := by
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [wt]

private theorem sum_eq_one_iff {n : ℕ} (hn : n ≤ 6) (b : Fin n → ℕ) :
    (∑ k : Fin n, (b k : ℚ) / ((k.val : ℚ) + 1) = 1) ↔ scaledSum n b = 60 := by
  have h60 : (60 : ℚ) ≠ 0 := by norm_num
  have hmul :
      (60 : ℚ) * ∑ k : Fin n, (b k : ℚ) / ((k.val : ℚ) + 1) = (scaledSum n b : ℚ) := by
    rw [Finset.mul_sum, scaledSum, Nat.cast_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    have hk : k.val < 6 := lt_of_lt_of_le k.isLt hn
    rw [Nat.cast_mul, ← wt_rat hk]
    ring
  constructor
  · intro h
    have hq : (scaledSum n b : ℚ) = (60 : ℚ) := by
      rw [← hmul, h, mul_one]
    exact_mod_cast hq
  · intro h
    have hq : (60 : ℚ) * ∑ k : Fin n, (b k : ℚ) / ((k.val : ℚ) + 1) = (60 : ℚ) * 1 := by
      rw [hmul, mul_one]
      exact_mod_cast h
    exact mul_left_cancel₀ h60 hq

private theorem scaledSum_succ (n : ℕ) (b : Fin (n + 1) → ℕ) :
    scaledSum (n + 1) b = scaledSum n (Fin.init b) + b (Fin.last n) * wt n := by
  unfold scaledSum
  rw [Fin.sum_univ_castSucc]
  rfl

private theorem card_scaled_eq_countWays (n target : ℕ) :
    ((Fintype.piFinset fun k : Fin n => Finset.range (k.val + 2)).filter
      (fun b : Fin n → ℕ => scaledSum n b = target)).card = countWays n target := by
  induction n generalizing target with
  | zero =>
    unfold countWays
    by_cases ht : target = 0
    · subst ht
      simp only [↓reduceIte]
      have hsing :
          ((Fintype.piFinset fun k : Fin 0 => Finset.range (k.val + 2)).filter
            (fun b : Fin 0 → ℕ => scaledSum 0 b = 0)) = {Fin.elim0} := by
        ext b
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
        constructor
        · intro _
          funext k
          exact k.elim0
        · rintro rfl
          exact ⟨fun k => k.elim0, by simp [scaledSum]⟩
      rw [hsing, Finset.card_singleton]
    · simp only [ht, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b _
      simp [scaledSum, Ne.symm ht]
  | succ n ih =>
    let S := (Fintype.piFinset fun k : Fin (n + 1) => Finset.range (k.val + 2)).filter
      (fun b : Fin (n + 1) → ℕ => scaledSum (n + 1) b = target)
    have hmaps : ∀ b ∈ S, b (Fin.last n) ∈ Finset.range (n + 2) := by
      intro b hb
      have hpi := (Finset.mem_filter.mp hb).1
      simpa using (Fintype.mem_piFinset.mp hpi) (Fin.last n)
    have hpart := Finset.card_eq_sum_card_fiberwise (f := fun b : Fin (n + 1) → ℕ => b (Fin.last n))
      (s := S) (t := Finset.range (n + 2)) hmaps
    change S.card = countWays (n + 1) target
    rw [hpart, countWays, sumRange_eq]
    refine Finset.sum_congr rfl ?_
    intro c hc
    by_cases hle : c * wt n ≤ target
    · simp only [hle, ↓reduceIte]
      rw [← ih (target - c * wt n)]
      symm
      refine Finset.card_bij (fun b' _ => Fin.snoc b' c) ?_ ?_ ?_
      · intro b' hb'
        rcases Finset.mem_filter.mp hb' with ⟨hpi', hsum'⟩
        refine Finset.mem_filter.mpr ⟨?_, by simp [Fin.snoc_last]⟩
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · refine Fintype.mem_piFinset.mpr ?_
          intro k
          refine Fin.lastCases ?_ ?_ k
          · simpa [Fin.snoc_last] using hc
          · intro j
            simpa [Fin.snoc_castSucc] using (Fintype.mem_piFinset.mp hpi') j
        · rw [scaledSum_succ, Fin.init_snoc, Fin.snoc_last, hsum']
          omega
      · intro b1 _ b2 _ heq
        funext j
        have := congrFun heq (Fin.castSucc j)
        simpa [Fin.snoc_castSucc] using this
      · intro b hb
        rcases Finset.mem_filter.mp hb with ⟨hbS, hlast⟩
        rcases Finset.mem_filter.mp hbS with ⟨hpi, hsum⟩
        refine ⟨Fin.init b, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨?_, ?_⟩
          · refine Fintype.mem_piFinset.mpr ?_
            intro j
            simpa [Fin.init] using (Fintype.mem_piFinset.mp hpi) (Fin.castSucc j)
          · rw [scaledSum_succ, hlast] at hsum
            omega
        · rw [← hlast, Fin.snoc_init_self]
    · simp only [hle, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b hbS hlast
      have hsum := (Finset.mem_filter.mp hbS).2
      rw [scaledSum_succ, hlast] at hsum
      omega

private theorem egyptCount_eq_countWays {n : ℕ} (hn : n ≤ 6) :
    egyptCount n = countWays n 60 := by
  unfold egyptCount
  rw [← card_scaled_eq_countWays n 60]
  congr 1
  ext b
  simp only [Finset.mem_filter]
  exact and_congr_right fun _ => sum_eq_one_iff hn b

private theorem countWays_list :
    [countWays 1 60, countWays 2 60, countWays 3 60, countWays 4 60, countWays 5 60, countWays 6 60] =
    [1, 2, 3, 5, 6, 13] := by
  decide +kernel

theorem solution : (List.range 6).map (fun i => egyptCount (i + 1)) = [1, 2, 3, 5, 6, 13] := by
  have hmap :
      (List.range 6).map (fun i => egyptCount (i + 1)) =
      [egyptCount 1, egyptCount 2, egyptCount 3, egyptCount 4, egyptCount 5, egyptCount 6] := by
    rfl
  rw [hmap,
    egyptCount_eq_countWays (by omega),
    egyptCount_eq_countWays (by omega),
    egyptCount_eq_countWays (by omega),
    egyptCount_eq_countWays (by omega),
    egyptCount_eq_countWays (by omega),
    egyptCount_eq_countWays (by omega)]
  exact countWays_list
