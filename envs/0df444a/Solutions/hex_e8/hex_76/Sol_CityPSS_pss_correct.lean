-- Prove2me | solution 1 for CityPSS.pss_correct
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:19:56.552191+00:00
-- url     : https://prove2.me/submissions/539e13fc-4550-40a5-a84a-86ef9ebb06ff

import Mathlib
import Definitions.hex_49.hex_03.Def_CityPSS

namespace CityPSS.Sol

/-! ### from Basic -/
open Classical in
lemma prob_eq_sum {Ω : Type*} [Fintype Ω] (E : Ω → Prop) :
    prob E = (∑ w, if E w then (1 : ℝ) else 0) / Fintype.card Ω := by
  unfold prob
  congr 1
  rw [Finset.sum_boole]

lemma prob_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  unfold prob; positivity

lemma prob_le_one {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : prob E ≤ 1 := by
  classical
  unfold prob
  rcases (Fintype.card Ω).eq_zero_or_pos with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast Finset.card_filter_le _ _

lemma prob_true {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) (h : ∀ w, E w) :
    prob E = 1 := by
  classical
  unfold prob
  have : (Finset.univ.filter E) = Finset.univ := by
    ext w; simp [h w]
  rw [this, Finset.card_univ, div_self]
  exact_mod_cast Fintype.card_ne_zero

lemma prob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (E : Ω' → Prop) :
    prob (fun w => E (e w)) = prob E := by
  classical
  rw [prob_eq_sum, prob_eq_sum, Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

lemma prob_mono {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ w, E w → F w) :
    prob E ≤ prob F := by
  classical
  unfold prob
  gcongr
  exact h _

lemma prob_fst {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (E : A → Prop) :
    prob (fun w : A × B => E w.1) = prob E := by
  classical
  unfold prob
  have hc : (Finset.univ.filter (fun w : A × B => E w.1)).card =
      (Finset.univ.filter E).card * Fintype.card B := by
    rw [← Finset.card_univ, ← Finset.card_product, ← Finset.filter_product_left,
      Finset.univ_product_univ]
  rw [hc, Fintype.card_prod]
  have : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  push_cast
  field_simp

lemma prob_eq_card_div {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = ((Finset.univ.filter E).card : ℝ) / Fintype.card Ω := by
  unfold prob; congr

lemma prob_congr {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ w, E w ↔ F w) :
    prob E = prob F := by
  congr 1; funext w; exact propext (h w)

/-! ## OComp lemmas -/

lemma run_bind {Q R α β S : Type} (O : S → Q → R × S) (c : OComp Q R α)
    (k : α → OComp Q R β) (s : S) :
    (c.bind k).run O s = (k (c.run O s).1).run O (c.run O s).2 := by
  induction c generalizing s with
  | ret a => rfl
  | query q k' ih => exact ih _ _

lemma queryAll_length {Q R A S : Type} (O : S → Q → R × S) (tag : A → Q) (l : List A)
    (s : S) : ((queryAll tag l).run O s).1.length = l.length := by
  induction l generalizing s with
  | nil => rfl
  | cons a as ih =>
    simp only [queryAll, OComp.run, run_bind]
    simp [ih]

/-! ### from Easy -/
theorem pss_correct' {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
    {M Rs W Γ : Type} [AddCommGroup Rs] (f : G ≃* G) (enc : G ≃ W × Rs × Γ)
    (h : M × Rs → W) (g : W → Rs × Γ) (m : M) (r : Rs) :
    pssVerify f enc h g m (pssSign f enc h g m r) ∧
      (enc (f (pssSign f enc h g m r))).2.1 - (g (enc (f (pssSign f enc h g m r))).1).1 = r := by
  simp [pssVerify, pssSign]

theorem prog_uniform' {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {P : Type}
    [Fintype P] [DecidableEq P] (f : G ≃* G) (y : G) (c : P → Bool) (E : (P → G) → Prop) :
    prob (fun s : P → G => E (fun p => if c p then y * f (s p) else f (s p))) = prob E := by
  let e : (P → G) ≃ (P → G) := Equiv.piCongrRight (fun p =>
    if c p then f.toEquiv.trans (Equiv.mulLeft y) else f.toEquiv)
  have he : ∀ s : P → G, e s = fun p => if c p then y * f (s p) else f (s p) := by
    intro s; funext p
    by_cases hc : c p <;> simp [e, hc]
  rw [← prob_equiv e E]
  simp only [he]

section FDH
variable {G : Type} [CommGroup G] {M : Type}

lemma queryAll_inl_fdh (f : G ≃* G) (H : M → G) (l : List M) (L : List M) :
    (queryAll Sum.inl l).run (fdhO f H) L = (l.map H, L) := by
  induction l generalizing L with
  | nil => rfl
  | cons a as ih =>
    simp only [queryAll, OComp.run, run_bind]
    simp [ih, fdhO]

lemma queryAll_inr_fdh (f : G ≃* G) (H : M → G) (l : List M) (L : List M) :
    (queryAll Sum.inr l).run (fdhO f H) L = (l.map (fun m => f.symm (H m)), L ++ l) := by
  induction l generalizing L with
  | nil => simp [queryAll, OComp.run]
  | cons a as ih =>
    simp only [queryAll, OComp.run, run_bind]
    simp [ih, fdhO]

lemma mem_others {q : ℕ} (i j : Fin (q + 1)) : j ∈ others i ↔ j ≠ i := by
  simp [others]

lemma zip_map_self {α β : Type*} (l : List α) (g : α → β) :
    l.zip (l.map g) = l.map (fun a => (a, g a)) := by
  induction l <;> simp_all

lemma getD_map_ofFn {q : ℕ} (msgs : Fin (q + 1) → M) (H : M → G) (j : Fin (q + 1)) :
    ((List.ofFn msgs).map H).getD j.val 1 = H (msgs j) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_ofFn, dif_pos j.isLt]
  rfl

lemma allValid_honest [DecidableEq G] (f : G ≃* G) {q : ℕ} (msgs : Fin (q + 1) → M) (H : M → G)
    (i : Fin (q + 1)) :
    allValid f ((List.ofFn msgs).map H) i
      (((others i).map msgs).map (fun m => f.symm (H m))) = true := by
  unfold allValid
  rw [List.all_eq_true, List.map_map, zip_map_self]
  intro p hp
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
  simp only [getD_map_ofFn, Function.comp, MulEquiv.apply_symm_apply, decide_true]

theorem ideal_wins' [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M] (f : G ≃* G) (q : ℕ) (msgs : Fin (q + 1) → M)
    (hm : Function.Injective msgs) :
    advFDH f (idealForger f q msgs) = 1 := by
  unfold advFDH
  apply prob_true
  rintro ⟨i, H⟩
  simp only [fdhWins, idealForger, run_bind, queryAll_inl_fdh, queryAll_inr_fdh, OComp.run]
  have hv := allValid_honest f msgs H (i : Fin (q + 1))
  simp only [hv]
  simp only [if_true, getD_map_ofFn, MulEquiv.apply_symm_apply, true_and, List.nil_append,
    List.mem_map, not_exists, not_and]
  exact ⟨getD_map_ofFn msgs H (i : Fin (q + 1)),
    fun j hj hji => (mem_others (i : Fin (q + 1)) j).1 hj (hm hji)⟩

end FDH

end CityPSS.Sol

open CityPSS CityPSS.Sol in
theorem solution {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
    {M Rs W Γ : Type} [AddCommGroup Rs] (f : G ≃* G) (enc : G ≃ W × Rs × Γ)
    (h : M × Rs → W) (g : W → Rs × Γ) (m : M) (r : Rs) :
    pssVerify f enc h g m (pssSign f enc h g m r) ∧
      (enc (f (pssSign f enc h g m r))).2.1 - (g (enc (f (pssSign f enc h g m r))).1).1 = r :=
  pss_correct' f enc h g m r
