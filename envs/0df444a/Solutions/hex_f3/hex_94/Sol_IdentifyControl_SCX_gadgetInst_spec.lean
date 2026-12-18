-- Prove2me | solution 1 for IdentifyControl.SCX.gadgetInst_spec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:04:05.860234+00:00
-- url     : https://prove2.me/submissions/103a3598-1848-407b-bd3c-728974deac8d

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_45.hex_41.Def_IdentifyControl_SetCoverGadget
import Theorems.hex_21.hex_de.Thm_IdentifyControl_card_Xsc

set_option autoImplicit false

namespace IdentifyControl.SCX

open SetCoverThreshold.SetCover

lemma getD_flatMap_unif {α β : Type} (l : List α) (f : α → List β) (L : ℕ)
    (hL : ∀ a, (f a).length = L) (d : β) :
    ∀ (t : ℕ) (ht : t < l.length) (i : ℕ), i < L →
      (l.flatMap f).getD (i + L * t) d = (f l[t]).getD i d := by
  induction l with
  | nil => intro t ht; simp at ht
  | cons a l ih =>
    intro t ht i hi
    rw [List.flatMap_cons]
    cases t with
    | zero =>
      rw [List.getD_append _ _ _ _ (by rw [hL]; simpa using hi)]
      simp
    | succ t =>
      rw [List.getD_append_right _ _ _ _ (by rw [hL]; nlinarith)]
      have : i + L * (t + 1) - (f a).length = i + L * t := by rw [hL]; ring_nf; omega
      rw [this, ih t (by simpa using ht) i hi]
      simp

lemma length_flatMap_unif {α β : Type} (l : List α) (f : α → List β) (L : ℕ)
    (hL : ∀ a, (f a).length = L) : (l.flatMap f).length = l.length * L := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, hL]; simp; ring

variable (I : SCInstance)

/-- the numbering of the arcs -/
def eA : Arc I.n I.sets.length ≃ Fin (gadgetInst I).m :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv

lemma eA_inl (T : Fin I.sets.length) (i : Fin (ll I.n)) :
    (eA I (Sum.inl (T, i))).val = i.val + ll I.n * T.val := by
  rfl

lemma eA_inr (j : Fin (kk I.n)) :
    (eA I (Sum.inr j)).val = I.sets.length * ll I.n + j.val := by
  rfl

/-- a 0/1 vector as a real vector -/
def realify {m : ℕ} (x : Fin m → Bool) : Fin m → ℝ := fun p => if x p then 1 else 0

lemma realify_inj {m : ℕ} : Function.Injective (realify (m := m)) := by
  intro x y h
  funext p
  have := congrFun h p
  unfold realify at this
  cases hx : x p <;> cases hy : y p <;> simp_all

lemma blk_len (u : Fin I.n) (i : ℕ) (T : Finset (Fin I.n)) :
    ((List.range (ll I.n)).map (fun i' => decide (i' = i ∧ u ∈ T))).length = ll I.n := by simp

lemma xrow_inl (u : Fin I.n) (i : ℕ) (T : Fin I.sets.length) (i' : Fin (ll I.n)) :
    (xrowList I u i).getD (eA I (Sum.inl (T, i'))).val false = decide (i'.val = i ∧ u ∈ I.sets[T]) := by
  rw [eA_inl, xrowList, List.getD_append]
  · rw [getD_flatMap_unif _ _ (ll I.n) (blk_len I u i) false T.val T.isLt i'.val i'.isLt]
    simp
  · rw [length_flatMap_unif _ _ (ll I.n) (blk_len I u i)]
    have := T.isLt; have := i'.isLt; nlinarith

lemma xrow_inr (u : Fin I.n) (i : ℕ) (j : Fin (kk I.n)) :
    (xrowList I u i).getD (eA I (Sum.inr j)).val false = u.val.testBit j.val := by
  rw [eA_inr, xrowList, List.getD_append_right]
  · rw [length_flatMap_unif _ _ (ll I.n) (blk_len I u i)]
    simp
  · rw [length_flatMap_unif _ _ (ll I.n) (blk_len I u i)]; omega

lemma brow_inl (h : ℕ) (T : Fin I.sets.length) (i' : Fin (ll I.n)) :
    (browList I h).getD (eA I (Sum.inl (T, i'))).val false = false := by
  rw [eA_inl, browList, List.getD_append]
  · simp
  · simp; have := T.isLt; have := i'.isLt; nlinarith

lemma brow_inr (h : ℕ) (j : Fin (kk I.n)) :
    (browList I h).getD (eA I (Sum.inr j)).val false = h.testBit j.val := by
  rw [eA_inr, browList, List.getD_append_right]
  · simp
  · simp

lemma row_eq (u : Fin I.n) (i : Fin (ll I.n)) :
    realify (fun p : Fin (gadgetInst I).m => (xrowList I u i).getD p.val false) =
      xui I.sets.get u i ∘ (eA I).symm := by
  funext p
  obtain ⟨a, rfl⟩ := (eA I).surjective p
  simp only [Function.comp_apply, Equiv.symm_apply_apply, realify]
  rcases a with ⟨T, i'⟩ | j
  · simp only [xrow_inl]
    simp [xui, Fin.ext_iff]
  · simp only [xrow_inr]
    simp [xui]

lemma brow_eq (h : ℕ) :
    realify (fun p : Fin (gadgetInst I).m => (browList I h).getD p.val false) =
      xbar I.n I.sets.length h ∘ (eA I).symm := by
  funext p
  obtain ⟨a, rfl⟩ := (eA I).surjective p
  simp only [Function.comp_apply, Equiv.symm_apply_apply, realify]
  rcases a with ⟨T, i'⟩ | j
  · simp only [brow_inl]; simp [xbar]
  · simp only [brow_inr]; simp [xbar]

lemma mem_gX (x : Fin (gadgetInst I).m → Bool) : x ∈ (gadgetInst I).X ↔
    (∃ (u : Fin I.n) (i : ℕ), i < ll I.n ∧
      (fun p : Fin (gadgetInst I).m => (xrowList I u i).getD p.val false) = x) ∨
    ∃ h : ℕ, h < ll I.n ∧ (fun p : Fin (gadgetInst I).m => (browList I h).getD p.val false) = x := by
  have hX : (gadgetInst I).X = (List.finRange I.n).flatMap (fun u => (List.range (ll I.n)).map
      (fun i (p : Fin (gadgetInst I).m) => (xrowList I u i).getD p.val false)) ++
      (List.range (ll I.n)).map (fun h (p : Fin (gadgetInst I).m) => (browList I h).getD p.val false) :=
    rfl
  rw [hX]
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_finRange,
    true_and]

lemma toSet_eq : (gadgetInst I).toSet =
    (fun v => v ∘ (eA I).symm) '' Xsc I.sets.get := by
  ext y
  simp only [ExplicitInst.toSet, Set.mem_image, Xsc]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hy : (fun e => if x e then (1 : ℝ) else 0) = realify x := rfl
    rw [hy]
    rw [mem_gX] at hx
    rcases hx with ⟨u, i, hi, rfl⟩ | ⟨h, hh, rfl⟩
    · exact ⟨_, Or.inl ⟨u, ⟨i, hi⟩, rfl⟩, (row_eq I u ⟨i, hi⟩).symm⟩
    · exact ⟨_, Or.inr ⟨h, hh, rfl⟩, (brow_eq I h).symm⟩
  · rintro ⟨v, hv, rfl⟩
    rcases hv with ⟨u, i, rfl⟩ | ⟨h, hh, rfl⟩
    · refine ⟨fun p => (xrowList I u i).getD p.val false, ?_, (row_eq I u i).symm⟩
      rw [mem_gX]
      exact Or.inl ⟨u, i.val, i.isLt, rfl⟩
    · refine ⟨fun p => (browList I h).getD p.val false, ?_, (brow_eq I h).symm⟩
      rw [mem_gX]
      exact Or.inr ⟨h, hh, rfl⟩

lemma ident_transport {α β : Type} (e : α ≃ β) (X : Set (α → ℝ)) (S : Finset α) :
    IsIdentifying X S ↔ IsIdentifying ((fun v => v ∘ e.symm) '' X) (S.map e.toEmbedding) := by
  constructor
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ hne
    have hne' : x ≠ x' := by rintro rfl; exact hne rfl
    obtain ⟨a, ha, hxa⟩ := h x hx x' hx' hne'
    exact ⟨e a, Finset.mem_map_of_mem _ ha, by simpa using hxa⟩
  · intro h x hx x' hx' hne
    have hne' : x ∘ e.symm ≠ x' ∘ e.symm := by
      intro heq; apply hne; funext a
      simpa using congrFun heq (e a)
    obtain ⟨b, hb, hxb⟩ := h _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ hne'
    rw [Finset.mem_map] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    exact ⟨a, ha, by simpa using hxb⟩

theorem gadgetInst_spec_main (hcov : I.Coverable) :
    (gadgetInst I).card = ll I.n * (I.n + 1) ∧
    ∃ e : Arc I.n I.sets.length ≃ Fin (gadgetInst I).m, ∀ S : Finset (Arc I.n I.sets.length),
      IsIdentifying (Xsc I.sets.get) S ↔ IsIdentifying (gadgetInst I).toSet (S.map e.toEmbedding) := by
  have hcov' : ∀ u : Fin I.n, ∃ T, u ∈ I.sets.get T := by
    intro u
    obtain ⟨T, hT, hu⟩ := hcov u
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hT
    exact ⟨i, hu⟩
  refine ⟨?_, eA I, fun S => by rw [toSet_eq]; exact ident_transport _ _ _⟩
  have h1 : (gadgetInst I).toSet = realify '' ((gadgetInst I).X.toFinset : Set _) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, List.mem_toFinset.mpr hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, List.mem_toFinset.mp hx, rfl⟩
  have h2 : (gadgetInst I).toSet.ncard = (gadgetInst I).card := by
    rw [h1, Set.ncard_image_of_injective _ realify_inj, Set.ncard_coe_finset]; rfl
  have h3 : (gadgetInst I).toSet.ncard = (Xsc I.sets.get).ncard := by
    rw [toSet_eq, Set.ncard_image_of_injective]
    intro v w hvw
    funext a
    simpa using congrFun hvw (eA I a)
  rw [← h2, h3, card_Xsc _ hcov']

end IdentifyControl.SCX

open IdentifyControl IdentifyControl.SCX SetCoverThreshold.SetCover in
theorem solution (I : SCInstance) (hcov : I.Coverable) :
    (gadgetInst I).card = ll I.n * (I.n + 1) ∧
    ∃ e : Arc I.n I.sets.length ≃ Fin (gadgetInst I).m, ∀ S : Finset (Arc I.n I.sets.length),
      IsIdentifying (Xsc I.sets.get) S ↔ IsIdentifying (gadgetInst I).toSet (S.map e.toEmbedding) :=
  gadgetInst_spec_main I hcov
