-- Prove2me | solution 1 for PolyTimeMBLG.Monotone.Alg.gen_mistakes
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:39:36.007031+00:00
-- url     : https://prove2.me/submissions/a16a0e95-7a26-4096-a25d-7d7066f6a344

import Theorems.hex_b2.hex_e2.Thm_PolyTimeMBLG_Monotone_Alg_count_bound
import Theorems.hex_7e.hex_f1.Thm_PolyTimeMBLG_Monotone_Alg_chooseOut_length
import Theorems.hex_e4.hex_ec.Thm_PolyTimeMBLG_Monotone_Alg_chooseOut_safe
import Theorems.hex_14.hex_ba.Thm_PolyTimeMBLG_Monotone_Alg_chooseOut_crucial
import Definitions.hex_e0.hex_59.Def_PolyTimeMBLG_Monotone_MonotoneFamily

namespace PolyTimeMBLG.Monotone.Alg.GMAux

open PolyTimeMBLG.Monotone PolyTimeMBLG.Monotone.Alg

theorem ofFn_getD (l : List Bool) (n : ℕ) (h : l.length = n) :
    List.ofFn (fun k : Fin n => l.getD k false) = l := by
  subst h
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp [List.getD_eq_getElem?_getD]

theorem histOf_succ (n : ℕ) (X : List (List Bool)) (k : ℕ) :
    histOf n X (k + 1) = histStep (n, X) (histOf n X k) k := by
  simp [histOf, List.range_succ, List.foldl_append]

theorem histOf_take (n : ℕ) (X : List (List Bool)) (i : ℕ) :
    ∀ k ≤ i, histOf n (X.take i) k = histOf n X k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [histOf_succ, histOf_succ, ih (by omega)]
    simp only [histStep, List.take_take, Nat.min_eq_left (show k ≤ i by omega)]

end PolyTimeMBLG.Monotone.Alg.GMAux

namespace PolyTimeMBLG.Monotone.Alg.GMAux

open PolyTimeMBLG.Monotone PolyTimeMBLG.Monotone.Alg

theorem main_bound (p : Polynomial ℝ) (n : ℕ) (L : Finset (Fin n → Bool))
    (hL : L ∈ monotoneFamily p n) (xs : List (Fin n → Bool)) (hxs : xs.Nodup)
    (hxL : xs.toFinset = L) :
    (mistakeCount gen L xs hxs : ℝ) ≤ ((n : ℝ) + 1) * p.eval (n : ℝ) := by
  classical
  obtain ⟨f, hmono, hcard, rfl⟩ := hL
  set X : List (List Bool) := xs.map List.ofFn with hX
  set H : ℕ → List (List Bool) := fun k => histOf n X k with hH
  have hlenL : (language f).card = xs.length := by
    rw [← hxL]; exact List.toFinset_card_of_nodup hxs
  -- the outputs
  let out : ℕ → List Bool := fun j => chooseOut n (X.take j) (H j)
  have hout_len : ∀ j, (out j).length = n := by
    intro j
    have := chooseOut_length (xs.take j) (H j)
    simpa [out, X, List.map_take] using this
  let o : ℕ → Fin n → Bool := fun j k => (out j).getD k false
  have hofn : ∀ j, List.ofFn (o j) = out j := fun j => ofFn_getD _ _ (hout_len j)
  let c : ℕ → Bool := fun j => (safeCands (X.take j)).isEmpty
  have hXtake : ∀ j, (xs.take j).map List.ofFn = X.take j := by
    intro j; simp [X, List.map_take]
  -- history recursion
  have hHsucc : ∀ j, H (j + 1) = if c j = true then H j ++ [out j] else H j := by
    intro j
    simp only [H, histOf_succ, histStep, c, out, chooseOut]
    split_ifs <;> simp_all
  have hcount : ∀ i (y : Fin n → Bool), (H i).count (List.ofFn y) =
      ((Finset.range i).filter (fun j => c j = true ∧ o j = y)).card := by
    intro i y
    induction i with
    | zero => simp [H, histOf]
    | succ i ih =>
      rw [hHsucc, Finset.range_add_one, Finset.filter_insert]
      have hni : i ∉ Finset.filter (fun j => c j = true ∧ o j = y) (Finset.range i) := by simp
      by_cases hc : c i = true
      · rw [if_pos hc]
        by_cases hoy : o i = y
        · subst hoy
          rw [if_pos ⟨hc, rfl⟩, Finset.card_insert_of_notMem hni, List.count_append, ih, hofn]
          simp
        · rw [if_neg (by tauto), List.count_append, ih]
          have : (out i == List.ofFn y) = false := by
            rw [← hofn]; simp only [beq_eq_false_iff_ne, ne_eq]
            intro h; exact hoy (List.ofFn_injective h)
          simp [List.count_cons, this]
      · rw [if_neg hc, if_neg (by tauto), ih]
  -- gen at prefixes
  have hgen : ∀ i (hi : i ≤ xs.length),
      gen ⟨n, ⟨xs.take i, hxs.sublist (List.take_sublist i xs)⟩⟩ = o i := by
    intro i hi
    funext k
    simp only [gen, core, o, out]
    rw [hXtake, List.length_take, show min i X.length = i by simp [X]; omega,
      histOf_take n X i i le_rfl]
  -- membership facts
  have hmemL : ∀ x, x ∈ xs → f x = true := by
    intro x hx
    have : x ∈ language f := by rw [← hxL]; simpa using hx
    simpa [language] using this
  -- count bound
  have hcb := count_bound xs hxs c o (by
    intro i hi hc
    have hcr := chooseOut_crucial (xs.take i) (H i) (by rw [hXtake]; exact hc)
    refine ⟨hcr.1, ?_⟩
    have hex : ∃ y, y ∉ xs.take i := ⟨xs[i], by
      intro hmem
      have := List.nodup_iff_injective_get.mp hxs
      rw [List.mem_iff_getElem] at hmem
      obtain ⟨j, hj, hjeq⟩ := hmem
      rw [List.length_take] at hj
      rw [List.getElem_take] at hjeq
      have := @this ⟨j, by omega⟩ ⟨i, hi⟩ (by simpa using hjeq)
      simp at this; omega⟩
    obtain ⟨o', ho', ho'S, -, hmin⟩ := hcr.2 hex
    have hoo : o i = o' := by
      apply List.ofFn_injective
      rw [hofn, ← ho']; simp only [out]; rw [hXtake]
    subst hoo
    refine ⟨ho'S, ?_⟩
    intro w hw hwmax
    rw [← hcount, ← hcount]
    exact hmin w hw hwmax)
  -- mistakes are crucial outputs on maxterms
  set T : Finset (Fin n → Bool) := Finset.univ.filter (fun x => IsMaxterm f x) with hT
  have hsub : (Finset.range (language f).card).filter (fun i =>
        gen ⟨n, ⟨xs.take i, hxs.sublist (List.take_sublist i xs)⟩⟩ ∉
          language f \ (xs.take i).toFinset) ⊆
      T.biUnion (fun t => (Finset.range xs.length).filter (fun j => c j = true ∧ o j = t)) := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_range, hlenL] at hi
    obtain ⟨hi, hmis⟩ := hi
    rw [hgen i hi.le] at hmis
    rw [Finset.mem_biUnion]
    by_cases hc : c i = true
    · have hcr := chooseOut_crucial (xs.take i) (H i) (by rw [hXtake]; exact hc)
      have hex : ∃ y, y ∉ xs.take i := by
        refine ⟨xs[i], fun hmem => ?_⟩
        have := List.nodup_iff_injective_get.mp hxs
        rw [List.mem_iff_getElem] at hmem
        obtain ⟨j, hj, hjeq⟩ := hmem
        rw [List.length_take] at hj
        rw [List.getElem_take] at hjeq
        have := @this ⟨j, by omega⟩ ⟨i, hi⟩ (by simpa using hjeq)
        simp at this; omega
      obtain ⟨o', ho', ho'S, hup, -⟩ := hcr.2 hex
      have hoo : o i = o' := by
        apply List.ofFn_injective
        rw [hofn, ← ho']; simp only [out]; rw [hXtake]
      subst hoo
      have hfo : f (o i) = false := by
        by_contra hf
        apply hmis
        rw [Finset.mem_sdiff]
        refine ⟨by simpa [language] using hf, by simpa using ho'S⟩
      refine ⟨o i, ?_, ?_⟩
      · rw [hT, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, hfo, ?_⟩
        intro z hz hle
        by_contra hnle
        have hlt : o i < z := lt_of_le_not_ge hle hnle
        have := hmemL z (List.mem_of_mem_take (hup z hlt))
        rw [this] at hz; exact Bool.noConfusion hz
      · simp [hi, hc]
    · exfalso
      have hcf : (safeCands ((xs.take i).map List.ofFn)).isEmpty = false := by
        rw [hXtake]; simpa [c] using hc
      obtain ⟨y, hy, hyS, x, hxS, hxy⟩ := chooseOut_safe (xs.take i) (H i) hcf
      have hoy : o i = y := by
        apply List.ofFn_injective
        rw [hofn, ← hy]; simp only [out]; rw [hXtake]
      apply hmis
      rw [hoy, Finset.mem_sdiff]
      refine ⟨?_, by simpa using hyS⟩
      have hfx := hmemL x (List.mem_of_mem_take hxS)
      have := hmono hxy
      rw [hfx] at this
      have hfy : f y = true := by
        revert this; cases f y <;> simp
      simpa [language] using hfy
  have hle := Finset.card_le_card hsub
  have hle2 := Finset.card_biUnion_le (s := T)
    (t := fun t => (Finset.range xs.length).filter (fun j => c j = true ∧ o j = t))
  have hle3 : ∑ t ∈ T, ((Finset.range xs.length).filter (fun j => c j = true ∧ o j = t)).card
      ≤ T.card * (n + 1) := by
    simpa using Finset.sum_le_card_nsmul T _ (n + 1) (fun t _ => hcb t)
  have hTcard : (numMaxterms f : ℝ) = T.card := by
    unfold numMaxterms
    rw [hT]
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x; simp
  have hmc : mistakeCount gen (language f) xs hxs ≤ T.card * (n + 1) := by
    unfold mistakeCount; omega
  have hT0 : (T.card : ℝ) ≤ p.eval (n : ℝ) := by rw [← hTcard]; exact hcard
  calc (mistakeCount gen (language f) xs hxs : ℝ) ≤ (T.card * (n + 1) : ℕ) := by
        exact_mod_cast hmc
    _ = ((n : ℝ) + 1) * T.card := by push_cast; ring
    _ ≤ ((n : ℝ) + 1) * p.eval (n : ℝ) := by
        apply mul_le_mul_of_nonneg_left hT0; positivity

end PolyTimeMBLG.Monotone.Alg.GMAux

open PolyTimeMBLG.Monotone PolyTimeMBLG.Monotone.Alg in
theorem solution (p : Polynomial ℝ) :
    MakesAtMostMistakes gen (monotoneFamily p) (fun n => ((n : ℝ) + 1) * p.eval (n : ℝ)) := by
  intro n _ L hL xs hxs hxL
  exact GMAux.main_bound p n L hL xs hxs hxL
