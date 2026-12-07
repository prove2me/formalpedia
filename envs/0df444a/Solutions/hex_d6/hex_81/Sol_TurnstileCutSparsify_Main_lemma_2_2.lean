-- Prove2me | solution 1 for TurnstileCutSparsify.Main.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T17:21:48.845867+00:00
-- url     : https://prove2.me/submissions/5715f4cb-67e9-402b-8089-8e1bf8bf50a2

import Mathlib
import Definitions.hex_7a.hex_f9.Def_TurnstileCutSparsify_Main_Graph

open scoped BigOperators Classical

namespace TurnstileCutSparsify.Main.L22

variable {n : ℕ}

/-- Total `w e / λ_e` over the edges with both endpoints in `U`. -/
noncomputable def F (x : Pair n → ℝ) (U : Finset (Fin n)) : ℝ :=
  ∑ e, if 0 < x e ∧ e.lo ∈ U ∧ e.hi ∈ U then x e / conn x e else 0

/-- Cut of `T` inside the graph induced on `U`. -/
noncomputable def C (x : Pair n → ℝ) (U T : Finset (Fin n)) : ℝ :=
  ∑ e, if (e.lo ∈ U ∧ e.hi ∈ U) ∧ crosses T e then x e else 0

lemma lo_ne_hi (e : Pair n) : e.lo ≠ e.hi := ne_of_lt e.2

lemma C_le_cut (x : Pair n → ℝ) (hx : ∀ e, 0 ≤ x e) (U S : Finset (Fin n)) :
    C x U (S ∩ U) ≤ cut x S := by
  unfold C cut
  apply Finset.sum_le_sum
  intro e _
  by_cases h1 : (e.lo ∈ U ∧ e.hi ∈ U) ∧ crosses (S ∩ U) e
  · have : crosses S e := by
      obtain ⟨⟨hl, hh⟩, hc⟩ := h1
      unfold crosses at hc ⊢
      simp only [Finset.mem_inter] at hc
      tauto
    simp [h1, this]
  · rw [if_neg h1]; split_ifs <;> simp [hx]

lemma split_sum (x : Pair n → ℝ) (U T : Finset (Fin n)) (hT : T ⊆ U) :
    F x U = F x T + F x (U \ T) +
      ∑ e, if 0 < x e ∧ ((e.lo ∈ U ∧ e.hi ∈ U) ∧ crosses T e) then x e / conn x e else 0 := by
  unfold F
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have hl := @hT e.lo
  have hh := @hT e.hi
  unfold crosses
  by_cases a1 : e.lo ∈ T <;> by_cases a2 : e.hi ∈ T <;> by_cases a3 : e.lo ∈ U <;>
    by_cases a4 : e.hi ∈ U <;> simp_all

lemma cross_le_one (x : Pair n → ℝ) (hx : ∀ e, 0 ≤ x e) (U T : Finset (Fin n))
    (hmin : ∀ S : Finset (Fin n), (∃ a ∈ S ∩ U, ∃ b ∈ U, b ∉ S) → C x U T ≤ C x U (S ∩ U)) :
    (∑ e, if 0 < x e ∧ ((e.lo ∈ U ∧ e.hi ∈ U) ∧ crosses T e) then x e / conn x e else 0) ≤ 1 := by
  set c := C x U T with hc
  -- every crossing edge has connectivity at least `c`
  have hconn : ∀ e : Pair n, (e.lo ∈ U ∧ e.hi ∈ U) → c ≤ conn x e := by
    intro e ⟨hl, hh⟩
    unfold conn connV
    rw [dif_neg (lo_ne_hi e)]
    refine Finset.le_inf' _ _ (fun S hS => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    calc c ≤ C x U (S ∩ U) := hmin S ⟨e.lo, Finset.mem_inter.2 ⟨hS.1, hl⟩, e.hi, hh, hS.2⟩
      _ ≤ cut x S := C_le_cut x hx U S
  have hterm : ∀ e : Pair n, ((e.lo ∈ U ∧ e.hi ∈ U) ∧ crosses T e) → x e ≤ c := by
    intro e he
    rw [hc]
    unfold C
    have := Finset.single_le_sum (f := fun e : Pair n =>
      if (e.lo ∈ U ∧ e.hi ∈ U) ∧ crosses T e then x e else 0)
      (fun i _ => by split_ifs <;> simp [hx]) (Finset.mem_univ e)
    simpa [he] using this
  by_cases hc0 : c ≤ 0
  · have : ∀ e : Pair n,
        (if 0 < x e ∧ ((e.lo ∈ U ∧ e.hi ∈ U) ∧ crosses T e) then x e / conn x e else 0) = 0 := by
      intro e
      rw [if_neg]
      rintro ⟨h1, h2⟩
      linarith [hterm e h2]
    simp [this]
  push Not at hc0
  calc (∑ e, if 0 < x e ∧ ((e.lo ∈ U ∧ e.hi ∈ U) ∧ crosses T e) then x e / conn x e else 0)
      ≤ ∑ e : Pair n, (if (e.lo ∈ U ∧ e.hi ∈ U) ∧ crosses T e then x e else 0) / c := by
        apply Finset.sum_le_sum
        intro e _
        by_cases h : 0 < x e ∧ ((e.lo ∈ U ∧ e.hi ∈ U) ∧ crosses T e)
        · rw [if_pos h, if_pos h.2]
          exact div_le_div_of_nonneg_left h.1.le hc0 (hconn e h.2.1)
        · rw [if_neg h]
          split_ifs <;> simp [hx, div_nonneg, hc0.le]
    _ = c / c := by rw [← Finset.sum_div]; rfl
    _ = 1 := div_self hc0.ne'

theorem main (x : Pair n → ℝ) (hx : ∀ e, 0 ≤ x e) :
    ∀ U : Finset (Fin n), U.Nonempty → F x U ≤ (U.card : ℝ) - 1 := by
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
  intro hU
  by_cases hcard : U.card ≤ 1
  · have h0 : F x U = 0 := by
      unfold F
      apply Finset.sum_eq_zero
      intro e _
      rw [if_neg]
      rintro ⟨_, hl, hh⟩
      exact lo_ne_hi e (Finset.card_le_one.1 hcard _ hl _ hh)
    have : (1 : ℝ) ≤ U.card := by exact_mod_cast hU.card_pos
    linarith
  push Not at hcard
  -- candidate sets: nonempty proper subsets of `U`
  set cands := U.powerset.filter (fun T => T.Nonempty ∧ T ≠ U) with hcands
  have hne : cands.Nonempty := by
    obtain ⟨a, ha⟩ := hU
    refine ⟨{a}, ?_⟩
    simp only [hcands, Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff]
    refine ⟨ha, Finset.singleton_nonempty a, ?_⟩
    intro h
    rw [← h] at hcard
    simp at hcard
  obtain ⟨T, hTm, hTmin⟩ := Finset.exists_min_image cands (C x U) hne
  simp only [hcands, Finset.mem_filter, Finset.mem_powerset] at hTm
  obtain ⟨hTU, hTne, hTneU⟩ := hTm
  have hssT : T ⊂ U := Finset.ssubset_iff_subset_ne.2 ⟨hTU, hTneU⟩
  have hdiff_ne : (U \ T).Nonempty := Finset.sdiff_nonempty.2 (fun h => hTneU
    (Finset.Subset.antisymm hTU h))
  have hssD : U \ T ⊂ U := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.sdiff_subset, ?_⟩
    intro h
    obtain ⟨a, ha⟩ := hTne
    have : a ∈ U \ T := by rw [h]; exact hTU ha
    exact (Finset.mem_sdiff.1 this).2 ha
  have h1 := ih T hssT hTne
  have h2 := ih (U \ T) hssD hdiff_ne
  have h3 := cross_le_one x hx U T (by
    rintro S ⟨a, ha, b, hb, hbS⟩
    apply hTmin
    simp only [hcands, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.inter_subset_right, ⟨a, ha⟩, ?_⟩
    intro h
    have : b ∈ S ∩ U := by rw [h]; exact hb
    exact hbS (Finset.mem_inter.1 this).1)
  have hcardU : (U.card : ℝ) = T.card + (U \ T).card := by
    rw [Finset.card_sdiff_of_subset hTU]
    have := Finset.card_le_card hTU
    push_cast [this]
    ring
  rw [split_sum x U T hTU, hcardU]
  linarith

end TurnstileCutSparsify.Main.L22

open TurnstileCutSparsify.Main in
theorem solution (n : ℕ) (hn : 2 ≤ n) (w : Pair n → ℕ) :
    ∑ e ∈ Finset.univ.filter (fun e => 0 < w e), (w e : ℝ) / conn (toR w) e ≤ (n : ℝ) - 1 := by
  have h := L22.main (toR w) (fun e => by simp [toR]) Finset.univ
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  simp only [Finset.card_univ, Fintype.card_fin] at h
  refine le_trans (le_of_eq ?_) h
  unfold L22.F
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  simp [toR]
