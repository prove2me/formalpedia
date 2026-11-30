-- Prove2me | solution 1 for OnlineThreeColorBounds.LowerBound.fold_simulation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:00:37.384049+00:00
-- url     : https://prove2.me/submissions/207c83af-28e2-4174-ad36-56a5897615ae

import Definitions.hex_3a.hex_61.Def_OnlineThreeColorBounds_LowerBound_Construction
set_option autoImplicit false

namespace OnlineThreeColorBounds.LowerBound
namespace OTCX

theorem neighborsAt_append_lt (h e : History) (i : ℕ) (hi : i < h.length) :
    neighborsAt (h ++ e) i = neighborsAt h i := by
  unfold neighborsAt; rw [List.getD_append _ _ _ _ hi]

theorem colorsAt_append_lt (h e : History) (i : ℕ) (hi : i < h.length) :
    colorsAt (h ++ e) i = colorsAt h i := by
  unfold colorsAt; rw [List.getD_append _ _ _ _ hi]

theorem neighborsAt_append_self (h : History) (s x : Finset ℕ) :
    neighborsAt (h ++ [(s, x)]) h.length = s := by
  unfold neighborsAt; rw [List.getD_append_right _ _ _ _ le_rfl]; simp

theorem colorsAt_append_self (h : History) (s x : Finset ℕ) :
    colorsAt (h ++ [(s, x)]) h.length = x := by
  unfold colorsAt; rw [List.getD_append_right _ _ _ _ le_rfl]; simp

theorem colorsAt_of_ge (h : History) (i : ℕ) (hi : h.length ≤ i) : colorsAt h i = ∅ := by
  unfold colorsAt; rw [List.getD_eq_default _ _ hi]

theorem neighborsAt_of_ge (h : History) (i : ℕ) (hi : h.length ≤ i) : neighborsAt h i = ∅ := by
  unfold neighborsAt; rw [List.getD_eq_default _ _ hi]

theorem neighborsAt_take (h : History) (k i : ℕ) (hi : i < k) :
    neighborsAt (h.take k) i = neighborsAt h i := by
  unfold neighborsAt
  rcases lt_or_ge i h.length with h1 | h1
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ h1]; simp
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ h1]

theorem colorsAt_take (h : History) (k i : ℕ) (hi : i < k) :
    colorsAt (h.take k) i = colorsAt h i := by
  unfold colorsAt
  rcases lt_or_ge i h.length with h1 | h1
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ h1]; simp
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ h1]

theorem colorsAt_subset_allColors (h : History) (i : ℕ) : colorsAt h i ⊆ allColors h := by
  rcases lt_or_ge i h.length with h1 | h1
  · intro c hc; unfold allColors; exact Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 h1, hc⟩
  · rw [colorsAt_of_ge _ _ h1]; exact Finset.empty_subset _

theorem allColors_append_mono (h e : History) : allColors h ⊆ allColors (h ++ e) := by
  intro c hc
  unfold allColors at hc ⊢
  obtain ⟨i, hi, hc⟩ := Finset.mem_biUnion.1 hc
  have hi' := Finset.mem_range.1 hi
  refine Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (by simp; omega), ?_⟩
  rw [colorsAt_append_lt _ _ _ hi']; exact hc

theorem colorCount_append_mono (h e : History) : colorCount h ≤ colorCount (h ++ e) :=
  Finset.card_le_card (allColors_append_mono h e)

def LegalRule (t : ℕ) (A : OnlineRule) : Prop := ∀ h s, LegalResponse t h s (A h s)

def fresh (t : ℕ) (h : History) : Finset ℕ :=
  (Finset.range t).image (fun i => i + ((allColors h).sup id + 1))

theorem fresh_legal (t : ℕ) (h : History) (s : Finset ℕ) : LegalResponse t h s (fresh t h) := by
  refine ⟨?_, ?_⟩
  · unfold fresh; rw [Finset.card_image_of_injective _ (fun a b hab => by simpa using hab)]; simp
  · intro j _
    rw [Finset.disjoint_left]
    intro c hc hc'
    unfold fresh at hc
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hc
    have := Finset.le_sup (f := id) (colorsAt_subset_allColors h j hc')
    simp only [id] at this; omega

def freshRule (t : ℕ) : OnlineRule := fun h _ => fresh t h

theorem freshRule_legal (t : ℕ) : LegalRule t (freshRule t) := fun h s => fresh_legal t h s

def Consistent (A : OnlineRule) (h : History) : Prop :=
  ∀ i < h.length, neighborsAt h i ⊆ Finset.range i ∧
    colorsAt h i = A (h.take i) (neighborsAt h i)

theorem take_append_le (h e : History) (i : ℕ) (hi : i ≤ h.length) :
    (h ++ e).take i = h.take i := List.take_append_of_le_length hi

theorem take_length_append (h e : History) : (h ++ e).take h.length = h := by simp

theorem legal_prefix {t : ℕ} {h e : History} (hl : LegalHistory t (h ++ e)) : LegalHistory t h := by
  intro i hi
  have hi' : i < (h ++ e).length := by simp; omega
  obtain ⟨h1, h2⟩ := hl i hi'
  rw [neighborsAt_append_lt _ _ _ hi] at h1 h2
  rw [colorsAt_append_lt _ _ _ hi, take_append_le _ _ _ hi.le] at h2
  exact ⟨h1, h2⟩

theorem legal_snoc {t : ℕ} {h : History} {s x : Finset ℕ} (hl : LegalHistory t h)
    (hs : s ⊆ Finset.range h.length) (hx : LegalResponse t h s x) :
    LegalHistory t (h ++ [(s, x)]) := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_or_ge i h.length with h1 | h1
  · rw [neighborsAt_append_lt _ _ _ h1, colorsAt_append_lt _ _ _ h1, take_append_le _ _ _ h1.le]
    exact hl i h1
  · have : i = h.length := by omega
    subst this
    rw [neighborsAt_append_self, colorsAt_append_self, take_length_append]
    exact ⟨hs, hx⟩

theorem feed_append (A : OnlineRule) (h0 : History) (l1 l2 : List (Finset ℕ)) :
    feed A h0 (l1 ++ l2) = feed A (feed A h0 l1) l2 := by
  induction l1 generalizing h0 with
  | nil => rfl
  | cons s ss ih => exact ih _

theorem feed_prefix (A : OnlineRule) (h0 : History) (l : List (Finset ℕ)) :
    ∃ e, feed A h0 l = h0 ++ e := by
  induction l generalizing h0 with
  | nil => exact ⟨[], by simp [feed]⟩
  | cons s ss ih =>
    obtain ⟨e, he⟩ := ih (h0 ++ [(s, A h0 s)])
    exact ⟨[(s, A h0 s)] ++ e, by simp only [feed]; rw [he]; simp⟩

theorem feed_legal (t : ℕ) (A : OnlineRule) (hA : LegalRule t A) (h0 : History)
    (l : List (Finset ℕ)) (hl0 : LegalHistory t h0)
    (hl : ∀ j (hj : j < l.length), l[j] ⊆ Finset.range (h0.length + j)) :
    LegalHistory t (feed A h0 l) := by
  induction l generalizing h0 with
  | nil => exact hl0
  | cons s ss ih =>
    simp only [feed]
    apply ih
    · have h0 := hl 0 (by simp)
      rw [List.getElem_cons_zero, Nat.add_zero] at h0
      exact legal_snoc hl0 h0 (hA _ _)
    · intro j hj
      have := hl (j + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

theorem earlierNeighbors_subset {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    earlierNeighbors G v ⊆ Finset.range v.val := by
  intro x hx
  unfold earlierNeighbors at hx
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  obtain ⟨w, ⟨hw, _⟩, rfl⟩ := hx
  exact Finset.mem_range.2 hw

theorem earlierNeighbors_historyGraph (h : History) (v : Fin h.length)
    (hv : neighborsAt h v.val ⊆ Finset.range v.val) :
    earlierNeighbors (historyGraph h) v = neighborsAt h v.val := by
  ext x
  unfold earlierNeighbors
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, ⟨hw, hadj⟩, rfl⟩
    have := hadj.2
    rwa [min_eq_left hw.le, max_eq_right hw.le] at this
  · intro hx
    have hxv : x < v.val := Finset.mem_range.1 (hv hx)
    refine ⟨⟨x, by omega⟩, ⟨hxv, ?_, ?_⟩, rfl⟩
    · intro he; rw [← he] at hxv; exact lt_irrefl _ hxv
    · show min x v.val ∈ neighborsAt h (max x v.val)
      rwa [min_eq_left hxv.le, max_eq_right hxv.le]

theorem feed_take (A : OnlineRule) (h : History) (hc : Consistent A h) :
    ∀ k (hk : k ≤ h.length),
      feed A [] (List.ofFn (fun i : Fin k => neighborsAt h i.val)) = h.take k := by
  intro k
  induction k with
  | zero => intro _; simp [feed]
  | succ k ih =>
    intro hk
    rw [List.ofFn_succ', List.concat_eq_append, feed_append]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (by omega)]
    simp only [feed]
    have hk' : k < h.length := by omega
    rw [List.take_add_one, List.getElem?_eq_getElem hk']
    simp only [Option.toList_some]
    congr 1
    rw [← (hc k hk').2]
    unfold neighborsAt colorsAt
    rw [List.getD_eq_getElem _ _ hk']

theorem run_historyGraph (A : OnlineRule) (h : History) (hc : Consistent A h) :
    run A (historyGraph h) = h := by
  unfold run
  have : (List.ofFn (earlierNeighbors (historyGraph h))) =
      List.ofFn (fun i : Fin h.length => neighborsAt h i.val) := by
    congr 1; funext i; exact earlierNeighbors_historyGraph h i (hc i i.isLt).1
  rw [this, feed_take A h hc h.length le_rfl, List.take_length]

theorem prefix_colorable (h e : History) (k : ℕ)
    (hk : (historyGraph (h ++ e)).Colorable k) : (historyGraph h).Colorable k := by
  have hle : h.length ≤ (h ++ e).length := by simp
  refine SimpleGraph.Colorable.of_hom ⟨Fin.castLE hle, ?_⟩ hk
  intro u v huv
  refine ⟨fun he => huv.1 (Fin.ext (by simpa using congrArg Fin.val he)), ?_⟩
  have hm : max u.val v.val < h.length := max_lt u.isLt v.isLt
  show min u.val v.val ∈ neighborsAt (h ++ e) (max u.val v.val)
  rw [neighborsAt_append_lt _ _ _ hm]; exact huv.2

theorem colorable_congr (h h' : History) (k : ℕ) (hl : h.length = h'.length)
    (hn : ∀ i, neighborsAt h i = neighborsAt h' i)
    (hk : (historyGraph h).Colorable k) : (historyGraph h').Colorable k := by
  refine SimpleGraph.Colorable.of_hom ⟨Fin.cast hl.symm, ?_⟩ hk
  intro u v huv
  refine ⟨fun he => huv.1 (Fin.ext (by simpa using congrArg Fin.val he)), ?_⟩
  show min u.val v.val ∈ neighborsAt h (max u.val v.val)
  rw [hn]; exact huv.2

def padG {m : ℕ} (G : SimpleGraph (Fin m)) (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := ∃ hu : u.val < m, ∃ hv : v.val < m, G.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩
  symm := ⟨fun u v ⟨hu, hv, h⟩ => ⟨hv, hu, h.symm⟩⟩
  loopless := ⟨fun u ⟨_, _, h⟩ => h.ne rfl⟩

theorem padG_colorable {m n k : ℕ} (G : SimpleGraph (Fin m)) (hk : 1 ≤ k) (hG : G.Colorable k) :
    (padG G n).Colorable k := by
  obtain ⟨C⟩ := hG
  refine ⟨SimpleGraph.Coloring.mk
    (fun v => if hv : v.val < m then C ⟨v.val, hv⟩ else ⟨0, hk⟩) ?_⟩
  intro u v ⟨hu, hv, hadj⟩
  simp only [hu, hv, dite_true]
  exact C.valid hadj

theorem earlierNeighbors_padG {m : ℕ} (G : SimpleGraph (Fin m)) (n : ℕ) (i : ℕ)
    (hi : i < m) (hin : i < n) :
    earlierNeighbors (padG G n) ⟨i, hin⟩ = earlierNeighbors G ⟨i, hi⟩ := by
  ext x
  unfold earlierNeighbors
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, ⟨hw, hu, hv, hadj⟩, rfl⟩
    exact ⟨⟨w.val, hu⟩, ⟨hw, hadj⟩, rfl⟩
  · rintro ⟨w, ⟨hw, hadj⟩, rfl⟩
    exact ⟨⟨w.val, by have := w.isLt; omega⟩, ⟨hw, w.isLt, hi, hadj⟩, rfl⟩

theorem run_padG (A : OnlineRule) {m : ℕ} (G : SimpleGraph (Fin m)) (n : ℕ) (hm : m ≤ n) :
    ∃ e, run A (padG G n) = run A G ++ e := by
  unfold run
  set l := List.ofFn (earlierNeighbors (padG G n))
  have htake : l.take m = List.ofFn (earlierNeighbors G) := by
    apply List.ext_getElem
    · simp [l]; omega
    · intro i h1 h2
      simp only [l, List.getElem_take, List.getElem_ofFn]
      simp at h2
      exact earlierNeighbors_padG G n i h2 (by omega)
  rw [← List.take_append_drop m l, feed_append, htake]
  exact feed_prefix A _ _

theorem properAt_mono (t k n m : ℕ) (A : OnlineRule) (hA : ProperAt t k n A) (hm : m ≤ n) :
    ProperAt t k m A := by
  intro G hG
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0
    unfold run
    have : List.ofFn (earlierNeighbors G) = [] := List.ofFn_zero
    rw [this]; exact fun i hi => by simp [feed] at hi
  · have hk : 1 ≤ k := by
      obtain ⟨C⟩ := hG
      have := (C ⟨0, h0⟩).isLt; omega
    obtain ⟨e, he⟩ := run_padG A G n hm
    have := hA (padG G n) (padG_colorable G hk hG)
    rw [he] at this
    exact legal_prefix this

theorem legalRule_properOn (t k : ℕ) (A : OnlineRule) (hA : LegalRule t A) : ProperOn t k A := by
  intro n G _
  unfold run
  apply feed_legal t A hA [] _ (fun i hi => by simp at hi)
  intro j hj
  simp only [List.getElem_ofFn, List.length_nil, Nat.zero_add]
  exact earlierNeighbors_subset G _

theorem play_consistent (A : OnlineRule) (S : Construction) (h : History) :
    ∃ e, play A S h = h ++ e ∧ ∀ i, h.length ≤ i → i < (play A S h).length →
      colorsAt (play A S h) i = A ((play A S h).take i) (neighborsAt (play A S h) i) := by
  induction S generalizing h with
  | stop => exact ⟨[], by simp [play], fun i h1 h2 => by simp [play] at h2; omega⟩
  | present s next ih =>
    obtain ⟨e, he, hc⟩ := ih (A h s) (h ++ [(s, A h s)])
    have hp : play A (.present s next) h = play A (next (A h s)) (h ++ [(s, A h s)]) := rfl
    refine ⟨[(s, A h s)] ++ e, by rw [hp, he]; simp, ?_⟩
    intro i h1 h2
    rw [hp] at h2 ⊢
    rcases Nat.lt_or_ge i (h.length + 1) with h3 | h3
    · have : i = h.length := by omega
      subst this
      have hl : h.length < (h ++ [(s, A h s)]).length := by simp
      rw [he, colorsAt_append_lt _ _ _ hl, neighborsAt_append_lt _ _ _ hl,
        take_append_le _ _ _ hl.le, colorsAt_append_self, neighborsAt_append_self,
        take_length_append]
    · exact hc i (by simp; omega) h2

def Ext (t : ℕ) (h h' : History) : Prop :=
  ∃ e, h' = h ++ e ∧ ∀ i, h.length ≤ i → i < h'.length →
    neighborsAt h' i ⊆ Finset.range i ∧ LegalResponse t (h'.take i) (neighborsAt h' i) (colorsAt h' i)

theorem Ext.refl (t : ℕ) (h : History) : Ext t h h := ⟨[], by simp, fun i h1 h2 => by omega⟩

theorem Ext.trans {t : ℕ} {h1 h2 h3 : History} (a : Ext t h1 h2) (b : Ext t h2 h3) : Ext t h1 h3 := by
  obtain ⟨e1, rfl, ha⟩ := a
  obtain ⟨e2, rfl, hb⟩ := b
  refine ⟨e1 ++ e2, by simp, ?_⟩
  intro i hi1 hi3
  rcases Nat.lt_or_ge i (h1 ++ e1).length with h2 | h2
  · rw [neighborsAt_append_lt _ _ _ h2, colorsAt_append_lt _ _ _ h2, take_append_le _ _ _ h2.le]
    exact ha i hi1 h2
  · exact hb i h2 hi3

theorem Ext.legal {t : ℕ} {h h' : History} (a : Ext t h h') (hl : LegalHistory t h) :
    LegalHistory t h' := by
  obtain ⟨e, rfl, ha⟩ := a
  intro i hi
  rcases Nat.lt_or_ge i h.length with h2 | h2
  · rw [neighborsAt_append_lt _ _ _ h2, colorsAt_append_lt _ _ _ h2, take_append_le _ _ _ h2.le]
    exact hl i h2
  · exact ha i h2 hi

theorem Ext.snoc {t : ℕ} {h : History} {s x : Finset ℕ} (hs : s ⊆ Finset.range h.length)
    (hx : LegalResponse t h s x) : Ext t h (h ++ [(s, x)]) := by
  refine ⟨[(s, x)], rfl, ?_⟩
  intro i h1 h2
  simp at h2
  have : i = h.length := by omega
  subst this
  rw [neighborsAt_append_self, colorsAt_append_self, take_length_append]
  exact ⟨hs, hx⟩

theorem legal_nil (t : ℕ) : LegalHistory t [] := fun i hi => by simp at hi

theorem AllOutcomes_mono {t : ℕ} {S : Construction} {h : History} {P Q : History → Prop}
    (hS : AllOutcomes t S h P) (hPQ : ∀ h', Ext t h h' → P h' → Q h') : AllOutcomes t S h Q := by
  induction S generalizing h with
  | stop => exact hPQ h (Ext.refl t h) hS
  | present s next ih =>
    refine ⟨hS.1, fun x hx => ih x (hS.2 x hx) (fun h' he hp => hPQ h' ?_ hp)⟩
    exact (Ext.snoc hS.1 hx).trans he

theorem AllOutcomes_ext {t : ℕ} {S : Construction} {h : History} {P : History → Prop}
    (hS : AllOutcomes t S h P) : AllOutcomes t S h (fun h' => P h' ∧ Ext t h h') :=
  AllOutcomes_mono hS (fun h' he hp => ⟨hp, he⟩)

theorem AllOutcomes_and {t : ℕ} {S : Construction} {h : History} {P Q : History → Prop}
    (hP : AllOutcomes t S h P) (hQ : AllOutcomes t S h Q) :
    AllOutcomes t S h (fun h' => P h' ∧ Q h') := by
  induction S generalizing h with
  | stop => exact ⟨hP, hQ⟩
  | present s next ih => exact ⟨hP.1, fun x hx => ih x (hP.2 x hx) (hQ.2 x hx)⟩

theorem AllOutcomes_exists {t : ℕ} {S : Construction} {h : History} {P : History → Prop}
    (hS : AllOutcomes t S h P) : ∃ h', Ext t h h' ∧ P h' := by
  induction S generalizing h with
  | stop => exact ⟨h, Ext.refl t h, hS⟩
  | present s next ih =>
    obtain ⟨h', he, hp⟩ := ih (fresh t h) (hS.2 _ (fresh_legal t h s))
    exact ⟨h', (Ext.snoc hS.1 (fresh_legal t h s)).trans he, hp⟩

noncomputable def pathRule (t : ℕ) (hp : History) : OnlineRule := by
  classical
  exact fun h' s' => if h'.length < hp.length ∧ h' = hp.take h'.length ∧
    s' = neighborsAt hp h'.length then colorsAt hp h'.length else fresh t h'

theorem pathRule_legal (t : ℕ) (hp : History) (hl : LegalHistory t hp) :
    LegalRule t (pathRule t hp) := by
  intro h' s'
  unfold pathRule
  split_ifs with hc
  · obtain ⟨h1, h2, h3⟩ := hc
    have := (hl _ h1).2
    rw [← h2, ← h3] at this
    exact this
  · exact fresh_legal t h' s'

theorem pathRule_consistent (t : ℕ) (hp : History) (hl : LegalHistory t hp) :
    Consistent (pathRule t hp) hp := by
  intro i hi
  refine ⟨(hl i hi).1, ?_⟩
  unfold pathRule
  have hlen : (hp.take i).length = i := by simp; omega
  rw [if_pos ⟨by omega, by rw [hlen], by rw [hlen]⟩, hlen]

theorem consistent_of_snoc {A : OnlineRule} {h : History} {s x : Finset ℕ}
    (hc : Consistent A (h ++ [(s, x)])) : Consistent A h ∧ A h s = x := by
  refine ⟨fun i hi => ?_, ?_⟩
  · have hi' : i < (h ++ [(s, x)]).length := by simp; omega
    have := hc i hi'
    rwa [neighborsAt_append_lt _ _ _ hi, colorsAt_append_lt _ _ _ hi,
      take_append_le _ _ _ hi.le] at this
  · have := (hc h.length (by simp)).2
    rw [neighborsAt_append_self, colorsAt_append_self, take_length_append] at this
    exact this.symm

theorem consistent_snoc {A : OnlineRule} {h : History} {s : Finset ℕ}
    (hc : Consistent A h) (hs : s ⊆ Finset.range h.length) :
    Consistent A (h ++ [(s, A h s)]) := by
  intro i hi
  simp at hi
  rcases Nat.lt_or_ge i h.length with h1 | h1
  · rw [neighborsAt_append_lt _ _ _ h1, colorsAt_append_lt _ _ _ h1, take_append_le _ _ _ h1.le]
    exact hc i h1
  · have : i = h.length := by omega
    subst this
    rw [neighborsAt_append_self, colorsAt_append_self, take_length_append]
    exact ⟨hs, rfl⟩

theorem AO_of_forces_aux {t K : ℕ} (S : Construction) (h : History) {P : History → Prop}
    (hS : AllOutcomes t S h P) (hl : LegalHistory t h)
    (hF : ∀ A, LegalRule t A → Consistent A h → K ≤ colorCount (play A S h)) :
    AllOutcomes t S h (fun h' => P h' ∧ K ≤ colorCount h') := by
  induction S generalizing h with
  | stop =>
    exact ⟨hS, hF _ (pathRule_legal t h hl) (pathRule_consistent t h hl)⟩
  | present s next ih =>
    refine ⟨hS.1, fun x hx => ih x _ (hS.2 x hx) (legal_snoc hl hS.1 hx) ?_⟩
    intro A hA hc
    obtain ⟨hc1, hc2⟩ := consistent_of_snoc hc
    have := hF A hA hc1
    have hp : play A (.present s next) h = play A (next (A h s)) (h ++ [(s, A h s)]) := rfl
    rw [hp, hc2] at this
    exact this

theorem AO_of_forces {t k K : ℕ} {S : Construction} {P : History → Prop} (hF : Forces t k K S)
    (hS : AllOutcomes t S [] P) :
    AllOutcomes t S [] (fun h => P h ∧ K ≤ colorCount h) :=
  AO_of_forces_aux S [] hS (legal_nil t)
    (fun A hA _ => hF A (legalRule_properOn t k A hA))

theorem play_of_AO_aux {t k : ℕ} {A : OnlineRule} {Φ : History → Prop}
    (hΦ : ∀ h', Φ h' → (historyGraph h').Colorable k ∧ ProperAt t k h'.length A) :
    ∀ (S : Construction) (h : History), Consistent A h → AllOutcomes t S h Φ →
      Φ (play A S h) ∧ Consistent A (play A S h) := by
  intro S
  induction S with
  | stop => intro h hc hS; exact ⟨hS, hc⟩
  | present s next ih =>
    intro h hc hS
    have hp : play A (.present s next) h = play A (next (A h s)) (h ++ [(s, A h s)]) := rfl
    rw [hp]
    have hx : LegalResponse t h s (A h s) := by
      obtain ⟨hf, ⟨e, rfl, _⟩, hΦf⟩ :
          ∃ hf, Ext t (h ++ [(s, fresh t h)]) hf ∧ Φ hf :=
        AllOutcomes_exists (hS.2 _ (fresh_legal t h s))
      obtain ⟨hcol, hprop⟩ := hΦ _ hΦf
      have hc0 := prefix_colorable _ _ _ hcol
      have hc1 : (historyGraph (h ++ [(s, A h s)])).Colorable k := by
        refine colorable_congr _ _ _ (by simp) (fun i => ?_) hc0
        rcases Nat.lt_or_ge i h.length with h1 | h1
        · rw [neighborsAt_append_lt _ _ _ h1, neighborsAt_append_lt _ _ _ h1]
        · rcases Nat.lt_or_ge h.length i with h2 | h2
          · rw [neighborsAt_of_ge _ _ (by simp; omega), neighborsAt_of_ge _ _ (by simp; omega)]
          · have : i = h.length := by omega
            subst this; rw [neighborsAt_append_self, neighborsAt_append_self]
      have hprop' := properAt_mono t k _ (h ++ [(s, A h s)]).length A hprop (by simp)
      have hcons := consistent_snoc hc hS.1
      have := hprop' _ hc1
      rw [run_historyGraph A _ hcons] at this
      have := (this h.length (by simp)).2
      rwa [neighborsAt_append_self, colorsAt_append_self, take_length_append] at this
    exact ih _ _ (consistent_snoc hc hS.1) (hS.2 _ hx)

theorem play_of_AO {t k n : ℕ} {S : Construction} {P : History → Prop} {A : OnlineRule}
    (hS : AllOutcomes t S [] (fun h => (historyGraph h).Colorable k ∧ h.length ≤ n ∧ P h))
    (hA : ProperAt t k n A) :
    P (play A S []) ∧ (historyGraph (play A S [])).Colorable k ∧ (play A S []).length ≤ n ∧
      Consistent A (play A S []) := by
  have := play_of_AO_aux (t := t) (k := k) (A := A)
    (Φ := fun h => (historyGraph h).Colorable k ∧ h.length ≤ n ∧ P h)
    (fun h' hh => ⟨hh.1, properAt_mono t k n _ A hA hh.2.1⟩) S [] (fun i hi => by simp at hi) hS
  exact ⟨this.1.2.2, this.1.1, this.1.2.1, this.2⟩

theorem forces_of_AO {t k K : ℕ} {S : Construction}
    (hS : AllOutcomes t S [] (fun h => (historyGraph h).Colorable k ∧ K ≤ colorCount h)) :
    Forces t k K S := by
  intro A hA
  exact (play_of_AO_aux (t := t) (k := k) (A := A)
    (Φ := fun h => (historyGraph h).Colorable k ∧ K ≤ colorCount h)
    (fun h' hh => ⟨hh.1, hA h'.length⟩) S [] (fun i hi => by simp at hi) hS).1.2

inductive Prog (α : Type) where
  | ret : α → Prog α
  | pres : Finset ℕ → (Finset ℕ → Prog α) → Prog α
  | get : (History → Prog α) → Prog α

def Prog.bind {α β : Type} : Prog α → (α → Prog β) → Prog β
  | .ret a, f => f a
  | .pres s k, f => .pres s (fun x => (k x).bind f)
  | .get k, f => .get (fun h => (k h).bind f)

def Prog.toC {α : Type} : Prog α → History → (α → History → Construction) → Construction
  | .ret a, h, c => c a h
  | .pres s k, h, c => .present s (fun x => (k x).toC (h ++ [(s, x)]) c)
  | .get k, h, c => (k h).toC h c

def Prog.AO {α : Type} (t : ℕ) : Prog α → History → (α → History → Prop) → Prop
  | .ret a, h, P => P a h
  | .pres s k, h, P => s ⊆ Finset.range h.length ∧
      ∀ x, LegalResponse t h s x → (k x).AO t (h ++ [(s, x)]) P
  | .get k, h, P => (k h).AO t h P

theorem Prog.AO_toC {α : Type} {t : ℕ} (p : Prog α) (h : History)
    (c : α → History → Construction) (P : History → Prop) :
    AllOutcomes t (p.toC h c) h P ↔ p.AO t h (fun a h' => AllOutcomes t (c a h') h' P) := by
  induction p generalizing h with
  | ret a => rfl
  | pres s k ih =>
    simp only [Prog.toC, Prog.AO, AllOutcomes]
    exact and_congr_right (fun _ => forall_congr' (fun x => imp_congr_right (fun _ => ih x _)))
  | get k ih => exact ih h h

theorem Prog.AO_bind {α β : Type} {t : ℕ} (p : Prog α) (f : α → Prog β) (h : History)
    (P : β → History → Prop) :
    (p.bind f).AO t h P ↔ p.AO t h (fun a h' => (f a).AO t h' P) := by
  induction p generalizing h with
  | ret a => rfl
  | pres s k ih =>
    simp only [Prog.bind, Prog.AO]
    exact and_congr_right (fun _ => forall_congr' (fun x => imp_congr_right (fun _ => ih x _)))
  | get k ih => exact ih h h

theorem Prog.AO_mono {α : Type} {t : ℕ} {p : Prog α} {h : History} {P Q : α → History → Prop}
    (hp : p.AO t h P) (hPQ : ∀ a h', Ext t h h' → P a h' → Q a h') : p.AO t h Q := by
  induction p generalizing h with
  | ret a => exact hPQ a h (Ext.refl t h) hp
  | pres s k ih =>
    refine ⟨hp.1, fun x hx => ih x (hp.2 x hx) (fun a h' he hpa => hPQ a h' ?_ hpa)⟩
    exact (Ext.snoc hp.1 hx).trans he
  | get k ih => exact ih h hp hPQ

theorem Prog.AO_and {α : Type} {t : ℕ} {p : Prog α} {h : History} {P Q : α → History → Prop}
    (hp : p.AO t h P) (hq : p.AO t h Q) : p.AO t h (fun a h' => P a h' ∧ Q a h') := by
  induction p generalizing h with
  | ret a => exact ⟨hp, hq⟩
  | pres s k ih => exact ⟨hp.1, fun x hx => ih x (hp.2 x hx) (hq.2 x hx)⟩
  | get k ih => exact ih h hp hq

end OTCX
end OnlineThreeColorBounds.LowerBound

set_option autoImplicit false

namespace OnlineThreeColorBounds.LowerBound
namespace OTCX

def colsOf (h : History) (S : Finset ℕ) : Finset ℕ := S.biUnion (colorsAt h)

def ampSize (j : ℕ) : ℕ := 2 ^ (j + 1) - 1

def amp (E : Finset ℕ) : ℕ → Prog (Finset ℕ × Finset ℕ)
  | 0 => .get (fun h => .pres E (fun _ => .ret ({h.length}, ∅)))
  | j + 1 => (amp E j).bind (fun p1 => (amp E j).bind (fun p2 => .get (fun h =>
      .pres (E ∪ p1.1) (fun _ => .get (fun h' =>
        if (colsOf h' (p2.1 ∪ {h.length})).card ≤ (colsOf h' (p1.1 ∪ p2.1)).card
        then .ret (p1.1 ∪ p2.1, p1.2 ∪ p2.2 ∪ {h.length})
        else .ret (p2.1 ∪ {h.length} ∪ p1.2, p2.2 ∪ p1.1))))))

structure AmpSpec (t : ℕ) (E : Finset ℕ) (j : ℕ) (h : History) (io : Finset ℕ × Finset ℕ)
    (h' : History) : Prop where
  len : h'.length = h.length + ampSize j
  cover : io.1 ∪ io.2 = Finset.Ico h.length h'.length
  disj : Disjoint io.1 io.2
  nbr : ∀ y ∈ Finset.Ico h.length h'.length, ∃ T : Finset ℕ, neighborsAt h' y = E ∪ T ∧
    T ⊆ Finset.Ico h.length y ∧ ∀ x ∈ T, (x ∈ io.1 ↔ y ∈ io.2)
  cols : t + j * ((t + 1) / 2) ≤ (colsOf h' io.1).card

structure Par where
  t : ℕ
  q : ℕ
  K : ℕ
  D : ℕ
  j : ℕ

def Par.B (P : Par) : ℕ := ampSize P.j

def Par.R (P : Par) : ℕ := P.K * P.q * P.D

def Par.W (P : Par) : ℕ := P.R * P.B

structure SimSt where
  cn : ℕ → ℕ → Finset ℕ
  sd : ℕ → Bool

noncomputable def colIdx (hq : History) (w : ℕ) : ℕ :=
  ((Finset.range hq.length).filter (fun u => w ∈ neighborsAt hq u)).card

noncomputable def extSet (hq : History) (st : SimSt) (s : Finset ℕ) : Finset ℕ :=
  s.biUnion (fun w => st.cn w (colIdx hq w))

def copies (j : ℕ) (E : Finset ℕ) : ℕ → Prog (List (Finset ℕ × Finset ℕ))
  | 0 => .ret []
  | k + 1 => (copies j E k).bind (fun L => (amp E j).bind (fun io => .ret (L ++ [io])))

def unionFst (L : List (Finset ℕ × Finset ℕ)) : Finset ℕ := L.foldr (fun p acc => p.1 ∪ acc) ∅

def GoodSel (P : Par) (m : ℕ) (h : History) (col : Finset ℕ) (sel : ℕ → ℕ → ℕ) : Prop :=
  col.card = P.q ∧
  (∀ i ∈ col, ∀ c < P.D, m ≤ sel i c ∧ sel i c < m + P.W ∧ i ∈ colorsAt h (sel i c)) ∧
  (∀ i ∈ col, ∀ i' ∈ col, ∀ c < P.D, ∀ c' < P.D, sel i c / P.B = sel i' c' / P.B →
    i = i' ∧ c = c')

noncomputable def newSt (P : Par) (st : SimSt) (v m : ℕ) (L : List (Finset ℕ × Finset ℕ))
    (sel : Option (Finset ℕ × (ℕ → ℕ → ℕ))) : SimSt where
  cn := fun w c => if w = v then
      (match sel with
       | some (col, f) => if c < P.D then col.image (fun i => f i c) else ∅
       | none => ∅)
    else st.cn w c
  sd := fun u => if m ≤ u then decide (u ∈ unionFst L) else st.sd u

noncomputable def block (P : Par) (hq : History) (st : SimSt) (s : Finset ℕ) :
    Prog (Option (Finset ℕ) × SimSt) :=
  haveI := Classical.propDecidable
  .get (fun h0 => (copies P.j (extSet hq st s) P.R).bind (fun L => .get (fun h1 =>
    if hs : ∃ col sel, GoodSel P h0.length h1 col sel then
      .ret (some hs.choose, newSt P st hq.length h0.length L (some (hs.choose, hs.choose_spec.choose)))
    else .ret (none, newSt P st hq.length h0.length L none))))

noncomputable def sim (P : Par) : Construction → History → SimSt → History → Construction
  | .stop, _, _, _ => .stop
  | .present s next, hq, st, ht => (block P hq st s).toC ht (fun r ht' => match r.1 with
      | none => .stop
      | some col => sim P (next col) (hq ++ [(s, col)]) r.2 ht')

def initSt : SimSt := ⟨fun _ _ => ∅, fun _ => false⟩

structure InvG (P : Par) (hq ht : History) (st : SimSt) : Prop where
  len : ht.length = hq.length * P.W
  qnbr : ∀ v < hq.length, neighborsAt hq v ⊆ Finset.range v
  edge : ∀ y < ht.length, ∀ x ∈ neighborsAt ht y, x < y ∧
    ((x / P.B = y / P.B ∧ st.sd x ≠ st.sd y) ∨
     (x / P.W ∈ neighborsAt hq (y / P.W) ∧
      x ∈ st.cn (x / P.W) (colIdx (hq.take (y / P.W)) (x / P.W))))
  cn_sub : ∀ w c, ∀ u ∈ st.cn w c, u / P.W = w ∧ c < P.D
  cn_inj : ∀ w c c' u u', u ∈ st.cn w c → u' ∈ st.cn w c' → u / P.B = u' / P.B →
    c = c' ∧ u = u'

structure Inv (P : Par) (hq ht : History) (st : SimSt) : Prop where
  g : InvG P hq ht st
  col : ∀ w < hq.length, ∀ c < P.D, colorsAt hq w ⊆ (st.cn w c).biUnion (colorsAt ht)
  legq : LegalHistory P.q hq
  legt : LegalHistory P.t ht

structure ParOK (P : Par) : Prop where
  t_pos : 1 ≤ P.t
  q_pos : 1 ≤ P.q
  K_pos : 1 ≤ P.K
  D_pos : 1 ≤ P.D
  enough : P.q ≤ P.t + P.j * ((P.t + 1) / 2)

end OTCX
end OnlineThreeColorBounds.LowerBound

set_option autoImplicit false

namespace OnlineThreeColorBounds.LowerBound
namespace OTCX

theorem amp_aux_set (P Q X : Finset ℕ) (a t : ℕ) (hP : a ≤ P.card) (hQ : a ≤ Q.card)
    (hX : X.card = t) (hXP : Disjoint X P) :
    a + (t + 1) / 2 ≤ max (P ∪ Q).card (Q ∪ X).card := by
  have h1 := Finset.card_sdiff_add_card Q P
  have h2 := Finset.card_union_add_card_inter Q X
  have h3 : Q ∩ X ⊆ Q \ P := by
    intro y hy
    rw [Finset.mem_inter] at hy
    rw [Finset.mem_sdiff]
    exact ⟨hy.1, fun hp => Finset.disjoint_left.1 hXP hy.2 hp⟩
  have h4 := Finset.card_le_card h3
  rw [Finset.union_comm Q P] at h1
  rcases le_total (P ∪ Q).card (Q ∪ X).card with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

theorem amp_aux_colsOf_append (h e : History) (S : Finset ℕ) (hS : ∀ i ∈ S, i < h.length) :
    colsOf (h ++ e) S = colsOf h S := by
  unfold colsOf
  exact Finset.biUnion_congr rfl (fun i hi => colorsAt_append_lt h e i (hS i hi))

theorem amp_aux_colsOf_union (h : History) (S T : Finset ℕ) :
    colsOf h (S ∪ T) = colsOf h S ∪ colsOf h T := by
  unfold colsOf; exact Finset.union_biUnion

theorem amp_aux_colsOf_single (h : History) (i : ℕ) : colsOf h {i} = colorsAt h i := by
  unfold colsOf; simp

theorem amp_aux_colsOf_mono (h : History) (S T : Finset ℕ) (hST : S ⊆ T) :
    colsOf h S ⊆ colsOf h T := by
  unfold colsOf; exact Finset.biUnion_subset_biUnion_of_subset_left _ hST

theorem amp_aux_ampSize_succ (j : ℕ) : ampSize (j + 1) = 2 * ampSize j + 1 := by
  unfold ampSize
  have : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
  rw [pow_succ]; omega

theorem amp_aux_mem_cover {I O : Finset ℕ} {a b : ℕ} (hc : I ∪ O = Finset.Ico a b) {x : ℕ}
    (hx : x ∈ I ∨ x ∈ O) : a ≤ x ∧ x < b := by
  have : x ∈ I ∪ O := Finset.mem_union.2 hx
  rw [hc, Finset.mem_Ico] at this; exact this

theorem amp_spec (t : ℕ) (E : Finset ℕ) (j : ℕ) (h : History) (hE : E ⊆ Finset.range h.length) :
    (amp E j).AO t h (fun io h' => AmpSpec t E j h io h') := by
  induction j generalizing h with
  | zero =>
    show E ⊆ Finset.range h.length ∧ ∀ x, LegalResponse t h E x → _
    refine ⟨hE, fun x hx => ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [ampSize]
    · ext y; simp
    · simp
    · intro y hy
      simp only [List.length_append, List.length_singleton, Finset.mem_Ico] at hy
      have : y = h.length := by omega
      subst this
      refine ⟨∅, ?_, Finset.empty_subset _, by simp⟩
      rw [neighborsAt_append_self]; simp
    · simp only [amp_aux_colsOf_single, colorsAt_append_self, hx.1]; simp
  | succ j ih =>
    show ((amp E j).bind _).AO t h _
    rw [Prog.AO_bind]
    refine Prog.AO_mono (ih h hE) ?_
    rintro ⟨I1, O1⟩ h1 ⟨e1, rfl, -⟩ sp1
    rw [Prog.AO_bind]
    have hE1 : E ⊆ Finset.range (h ++ e1).length := by
      intro y hy; have := Finset.mem_range.1 (hE hy); simp; omega
    refine Prog.AO_mono (ih (h ++ e1) hE1) ?_
    rintro ⟨I2, O2⟩ h2 ⟨e2, rfl, -⟩ sp2
    set H1 := h ++ e1 with hH1
    set H2 := H1 ++ e2 with hH2
    have L1 := sp1.len
    have L2 := sp2.len
    have hI1 : ∀ y ∈ I1, h.length ≤ y ∧ y < H1.length :=
      fun y hy => amp_aux_mem_cover sp1.cover (Or.inl hy)
    have hO1 : ∀ y ∈ O1, h.length ≤ y ∧ y < H1.length :=
      fun y hy => amp_aux_mem_cover sp1.cover (Or.inr hy)
    have hI2 : ∀ y ∈ I2, H1.length ≤ y ∧ y < H2.length :=
      fun y hy => amp_aux_mem_cover sp2.cover (Or.inl hy)
    have hO2 : ∀ y ∈ O2, H1.length ≤ y ∧ y < H2.length :=
      fun y hy => amp_aux_mem_cover sp2.cover (Or.inr hy)
    have d1 := Finset.disjoint_left.1 sp1.disj
    have d2 := Finset.disjoint_left.1 sp2.disj
    show (E ∪ I1) ⊆ Finset.range H2.length ∧ ∀ x, LegalResponse t H2 (E ∪ I1) x → _
    refine ⟨?_, fun x hx => ?_⟩
    · intro y hy
      rcases Finset.mem_union.1 hy with hy | hy
      · have := Finset.mem_range.1 (hE hy); rw [Finset.mem_range]; omega
      · have := hI1 y hy; rw [Finset.mem_range]; omega
    set H3 := H2 ++ [(E ∪ I1, x)] with hH3
    have L3 : H3.length = H2.length + 1 := by simp [hH3]

    have cP : colsOf H3 I1 = colsOf H1 I1 := by
      rw [hH3, hH2, List.append_assoc, amp_aux_colsOf_append]
      exact fun i hi => (hI1 i hi).2
    have cQ : colsOf H3 I2 = colsOf H2 I2 := by
      rw [hH3, amp_aux_colsOf_append]
      exact fun i hi => (hI2 i hi).2
    have cX : colorsAt H3 H2.length = x := colorsAt_append_self _ _ _
    have hXP : Disjoint x (colsOf H3 I1) := by
      rw [Finset.disjoint_left]
      intro c hcx hcP
      unfold colsOf at hcP
      obtain ⟨i, hi, hci⟩ := Finset.mem_biUnion.1 hcP
      have hlt := (hI1 i hi).2
      have := hx.2 i (Finset.mem_union_right _ hi)
      rw [hH3, hH2, List.append_assoc, colorsAt_append_lt _ _ _ hlt] at hci
      rw [hH2, colorsAt_append_lt _ _ _ hlt] at this
      exact Finset.disjoint_left.1 this hcx hci
    have key := amp_aux_set (colsOf H3 I1) (colsOf H3 I2) x (t + j * ((t + 1) / 2)) t
      (by rw [cP]; exact sp1.cols) (by rw [cQ]; exact sp2.cols) hx.1 hXP
    have eAB : colsOf H3 (I1 ∪ I2) = colsOf H3 I1 ∪ colsOf H3 I2 := amp_aux_colsOf_union _ _ _
    have eQX : colsOf H3 (I2 ∪ {H2.length}) = colsOf H3 I2 ∪ x := by
      rw [amp_aux_colsOf_union, amp_aux_colsOf_single, cX]
    have hsz : t + (j + 1) * ((t + 1) / 2) = t + j * ((t + 1) / 2) + (t + 1) / 2 := by ring

    have nb1 : ∀ y, y < H1.length → neighborsAt H3 y = neighborsAt H1 y := by
      intro y hy
      rw [hH3, hH2, List.append_assoc, neighborsAt_append_lt _ _ _ hy]
    have nb2 : ∀ y, y < H2.length → neighborsAt H3 y = neighborsAt H2 y := by
      intro y hy
      rw [hH3, neighborsAt_append_lt _ _ _ hy]
    have nb3 : neighborsAt H3 H2.length = E ∪ I1 := neighborsAt_append_self _ _ _
    show (if (colsOf H3 (I2 ∪ {H2.length})).card ≤ (colsOf H3 (I1 ∪ I2)).card
        then Prog.ret (I1 ∪ I2, O1 ∪ O2 ∪ {H2.length})
        else Prog.ret (I2 ∪ {H2.length} ∪ O1, O2 ∪ I1)).AO t H3 _
    split_ifs with hif
    ·
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [L3, L2, L1, amp_aux_ampSize_succ]; ring
      · ext y
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
        constructor
        · rintro ((h' | h') | (h' | h') | h')
          · have := hI1 y h'; omega
          · have := hI2 y h'; omega
          · have := hO1 y h'; omega
          · have := hO2 y h'; omega
          · omega
        · intro hy
          rcases lt_or_ge y H1.length with h5 | h5
          · have : y ∈ I1 ∪ O1 := by rw [sp1.cover, Finset.mem_Ico]; omega
            rcases Finset.mem_union.1 this with h' | h' <;> tauto
          · rcases lt_or_ge y H2.length with h6 | h6
            · have : y ∈ I2 ∪ O2 := by rw [sp2.cover, Finset.mem_Ico]; omega
              rcases Finset.mem_union.1 this with h' | h' <;> tauto
            · right; right; omega
      · rw [Finset.disjoint_left]
        intro y hy hy'
        simp only [Finset.mem_union, Finset.mem_singleton] at hy hy'
        rcases hy with h' | h'
        · rcases hy' with (h'' | h'') | h''
          · exact d1 h' h''
          · have := hI1 y h'; have := hO2 y h''; omega
          · have := hI1 y h'; omega
        · rcases hy' with (h'' | h'') | h''
          · have := hI2 y h'; have := hO1 y h''; omega
          · exact d2 h' h''
          · have := hI2 y h'; omega
      · intro y hy
        rw [Finset.mem_Ico] at hy
        rcases lt_or_ge y H1.length with h5 | h5
        · obtain ⟨T, hT, hTs, hTx⟩ := sp1.nbr y (by rw [Finset.mem_Ico]; omega)
          refine ⟨T, by rw [nb1 y h5]; exact hT, hTs.trans (Finset.Ico_subset_Ico le_rfl le_rfl), ?_⟩
          intro z hz
          have hz' := Finset.mem_Ico.1 (hTs hz)
          simp only [Finset.mem_union, Finset.mem_singleton]
          constructor
          · rintro (h' | h')
            · exact Or.inl (Or.inl ((hTx z hz).1 h'))
            · have := hI2 z h'; omega
          · rintro ((h' | h') | h')
            · exact Or.inl ((hTx z hz).2 h')
            · have := hO2 y h'; omega
            · omega
        rcases lt_or_ge y H2.length with h6 | h6
        · obtain ⟨T, hT, hTs, hTx⟩ := sp2.nbr y (by rw [Finset.mem_Ico]; omega)
          refine ⟨T, by rw [nb2 y h6]; exact hT, ?_, ?_⟩
          · intro z hz; have := Finset.mem_Ico.1 (hTs hz); rw [Finset.mem_Ico]; omega
          intro z hz
          have hz' := Finset.mem_Ico.1 (hTs hz)
          simp only [Finset.mem_union, Finset.mem_singleton]
          constructor
          · rintro (h' | h')
            · have := hI1 z h'; omega
            · exact Or.inl (Or.inr ((hTx z hz).1 h'))
          · rintro ((h' | h') | h')
            · have := hO1 y h'; omega
            · exact Or.inr ((hTx z hz).2 h')
            · omega
        · have hy3 : y = H2.length := by omega
          subst hy3
          refine ⟨I1, nb3, ?_, ?_⟩
          · intro z hz; have := hI1 z hz; rw [Finset.mem_Ico]; omega
          · intro z hz; simp [hz]
      · rw [hsz, eAB]
        rw [eAB, eQX] at hif
        rw [max_eq_left hif] at key; exact key
    ·
      push Not at hif
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [L3, L2, L1, amp_aux_ampSize_succ]; ring
      · ext y
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
        constructor
        · rintro (((h' | h') | h') | (h' | h'))
          · have := hI2 y h'; omega
          · omega
          · have := hO1 y h'; omega
          · have := hO2 y h'; omega
          · have := hI1 y h'; omega
        · intro hy
          rcases lt_or_ge y H1.length with h5 | h5
          · have : y ∈ I1 ∪ O1 := by rw [sp1.cover, Finset.mem_Ico]; omega
            rcases Finset.mem_union.1 this with h' | h' <;> tauto
          · rcases lt_or_ge y H2.length with h6 | h6
            · have : y ∈ I2 ∪ O2 := by rw [sp2.cover, Finset.mem_Ico]; omega
              rcases Finset.mem_union.1 this with h' | h' <;> tauto
            · left; left; right; omega
      · rw [Finset.disjoint_left]
        intro y hy hy'
        simp only [Finset.mem_union, Finset.mem_singleton] at hy hy'
        rcases hy with (h' | h') | h'
        · rcases hy' with h'' | h''
          · exact d2 h' h''
          · have := hI2 y h'; have := hI1 y h''; omega
        · rcases hy' with h'' | h''
          · have := hO2 y h''; omega
          · have := hI1 y h''; omega
        · rcases hy' with h'' | h''
          · have := hO1 y h'; have := hO2 y h''; omega
          · exact d1 h'' h'
      · intro y hy
        rw [Finset.mem_Ico] at hy
        rcases lt_or_ge y H1.length with h5 | h5
        · obtain ⟨T, hT, hTs, hTx⟩ := sp1.nbr y (by rw [Finset.mem_Ico]; omega)
          refine ⟨T, by rw [nb1 y h5]; exact hT, hTs.trans (Finset.Ico_subset_Ico le_rfl le_rfl), ?_⟩
          intro z hz
          have hz' := Finset.mem_Ico.1 (hTs hz)
          have hyIO : y ∈ I1 ∪ O1 := by rw [sp1.cover, Finset.mem_Ico]; omega
          have hzIO : z ∈ I1 ∪ O1 := by rw [sp1.cover, Finset.mem_Ico]; omega
          have hx' := hTx z hz
          simp only [Finset.mem_union, Finset.mem_singleton]
          constructor
          · rintro ((h' | h') | h')
            · have := hI2 z h'; omega
            · omega
            · right
              rcases Finset.mem_union.1 hyIO with h'' | h''
              · exact h''
              · exact absurd (hx'.2 h'') (fun hh => d1 hh h')
          · rintro (h' | h')
            · have := hO2 y h'; omega
            · rcases Finset.mem_union.1 hzIO with h'' | h''
              · exact absurd (hx'.1 h'') (fun hh => d1 h' hh)
              · exact Or.inr h''
        rcases lt_or_ge y H2.length with h6 | h6
        · obtain ⟨T, hT, hTs, hTx⟩ := sp2.nbr y (by rw [Finset.mem_Ico]; omega)
          refine ⟨T, by rw [nb2 y h6]; exact hT, ?_, ?_⟩
          · intro z hz; have := Finset.mem_Ico.1 (hTs hz); rw [Finset.mem_Ico]; omega
          intro z hz
          have hz' := Finset.mem_Ico.1 (hTs hz)
          simp only [Finset.mem_union, Finset.mem_singleton]
          constructor
          · rintro ((h' | h') | h')
            · exact Or.inl ((hTx z hz).1 h')
            · omega
            · have := hO1 z h'; omega
          · rintro (h' | h')
            · exact Or.inl (Or.inl ((hTx z hz).2 h'))
            · have := hI1 y h'; omega
        · have hy3 : y = H2.length := by omega
          subst hy3
          refine ⟨I1, nb3, ?_, ?_⟩
          · intro z hz; have := hI1 z hz; rw [Finset.mem_Ico]; omega
          · intro z hz
            have hz1 := hI1 z hz
            simp only [Finset.mem_union, Finset.mem_singleton]
            constructor
            · rintro ((h' | h') | h')
              · have := hI2 z h'; omega
              · omega
              · exact absurd h' (d1 hz)
            · rintro (h' | h')
              · have := hO2 _ h'; omega
              · have := hI1 _ h'; omega
      · rw [hsz]
        rw [eAB, eQX] at hif
        rw [max_eq_right hif.le] at key
        refine key.trans (Finset.card_le_card ?_)
        rw [← eQX]
        apply amp_aux_colsOf_mono
        intro z hz
        simp only [Finset.mem_union, Finset.mem_singleton] at hz ⊢
        tauto

end OTCX
end OnlineThreeColorBounds.LowerBound

set_option autoImplicit false

namespace OnlineThreeColorBounds.LowerBound
namespace OTCX

theorem cnt_disjoint_subsets (D : ℕ) (T : ℕ → Finset ℕ) :
    ∀ col : Finset ℕ, (∀ i ∈ col, col.card * D ≤ (T i).card) →
      ∃ S : ℕ → Finset ℕ, (∀ i ∈ col, S i ⊆ T i ∧ (S i).card = D) ∧
        (∀ i ∈ col, ∀ i' ∈ col, i ≠ i' → Disjoint (S i) (S i')) := by
  intro col
  induction col using Finset.induction_on with
  | empty => intro _; exact ⟨fun _ => ∅, by simp, by simp⟩
  | @insert a s ha ih =>
    intro hT
    rw [Finset.card_insert_of_notMem ha] at hT
    obtain ⟨S, hS1, hS2⟩ := ih (fun i hi => le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
      (hT i (Finset.mem_insert_of_mem hi)))
    have hU : (s.biUnion S).card ≤ s.card * D := by
      refine le_trans Finset.card_biUnion_le ?_
      rw [Finset.sum_congr rfl (fun i hi => (hS1 i hi).2)]; simp
    have hav : D ≤ (T a \ s.biUnion S).card := by
      have h1 := Finset.le_card_sdiff (s.biUnion S) (T a)
      have h2 := hT a (Finset.mem_insert_self _ _)
      rw [Nat.succ_mul] at h2
      omega
    obtain ⟨Sa, hSa, hSac⟩ := Finset.exists_subset_card_eq hav
    refine ⟨Function.update S a Sa, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · simp only [Function.update_self]
        exact ⟨fun x hx => (Finset.mem_sdiff.1 (hSa hx)).1, hSac⟩
      · have hia : i ≠ a := fun h => ha (h ▸ hi)
        simp only [Function.update_of_ne hia]; exact hS1 i hi
    · have key : ∀ i ∈ s, Disjoint Sa (S i) := by
        intro i hi
        rw [Finset.disjoint_left]
        intro x hx hx'
        exact (Finset.mem_sdiff.1 (hSa hx)).2 (Finset.mem_biUnion.2 ⟨i, hi, hx'⟩)
      intro i hi i' hi' hne
      by_cases hia : i = a <;> by_cases hia' : i' = a
      · exact absurd (hia.trans hia'.symm) hne
      · subst hia
        have hi's : i' ∈ s := (Finset.mem_insert.1 hi').resolve_left hia'
        simp only [Function.update_self, Function.update_of_ne hia']; exact key i' hi's
      · subst hia'
        have his : i ∈ s := (Finset.mem_insert.1 hi).resolve_left hia
        simp only [Function.update_self, Function.update_of_ne hia]; exact (key i his).symm
      · have his : i ∈ s := (Finset.mem_insert.1 hi).resolve_left hia
        have hi's : i' ∈ s := (Finset.mem_insert.1 hi').resolve_left hia'
        simp only [Function.update_of_ne hia, Function.update_of_ne hia']
        exact hS2 i his i' hi's hne

theorem select_colors (K q D R : ℕ) (hR : R = K * q * D) (hq : 1 ≤ q) (hD : 1 ≤ D)
    (U : Finset ℕ) (hU : U.card < K) (Col : ℕ → Finset ℕ)
    (hCol : ∀ k < R, Col k ⊆ U ∧ q ≤ (Col k).card) :
    ∃ col : Finset ℕ, col.card = q ∧ col ⊆ U ∧ ∃ g : ℕ → ℕ → ℕ,
      (∀ i ∈ col, ∀ c < D, g i c < R ∧ i ∈ Col (g i c)) ∧
      (∀ i ∈ col, ∀ i' ∈ col, ∀ c < D, ∀ c' < D, g i c = g i' c' → i = i' ∧ c = c') := by
  classical
  set T : ℕ → Finset ℕ := fun i => (Finset.range R).filter (fun k => i ∈ Col k) with hTdef
  set Big := U.filter (fun i => q * D ≤ (T i).card) with hBig

  have hsum : R * q ≤ ∑ i ∈ U, (T i).card := by
    have h1 : ∑ k ∈ Finset.range R, (Col k).card = ∑ i ∈ U, (T i).card := by
      have : ∀ k ∈ Finset.range R, (Col k).card = ∑ i ∈ U, if i ∈ Col k then 1 else 0 := by
        intro k hk
        rw [← Finset.card_filter]
        congr 1
        ext i; simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨(hCol k (Finset.mem_range.1 hk)).1 h, h⟩, fun h => h.2⟩
      rw [Finset.sum_congr rfl this, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hTdef]; simp only; rw [Finset.card_filter]
    rw [← h1]
    have : ∑ k ∈ Finset.range R, q ≤ ∑ k ∈ Finset.range R, (Col k).card :=
      Finset.sum_le_sum (fun k hk => (hCol k (Finset.mem_range.1 hk)).2)
    simpa using this
  have hTle : ∀ i, (T i).card ≤ R := fun i => by
    rw [hTdef]; exact le_trans (Finset.card_filter_le _ _) (by simp)
  have hsplit : ∑ i ∈ U, (T i).card ≤ Big.card * R + (U.card - Big.card) * (q * D - 1) := by
    rw [← Finset.sum_filter_add_sum_filter_not U (fun i => q * D ≤ (T i).card)]
    have hc : (U.filter (fun i => ¬ q * D ≤ (T i).card)).card = U.card - Big.card := by
      have := Finset.card_filter_add_card_filter_not (s := U) (fun i => q * D ≤ (T i).card)
      rw [hBig]; omega
    refine add_le_add ?_ ?_
    · have := Finset.sum_le_card_nsmul Big (fun i => (T i).card) R (fun i _ => hTle i)
      simpa [hBig] using this
    · have := Finset.sum_le_card_nsmul (U.filter (fun i => ¬ q * D ≤ (T i).card))
        (fun i => (T i).card) (q * D - 1) (fun i hi => by
          have := (Finset.mem_filter.1 hi).2; omega)
      rw [hc] at this; simpa using this
  have hBigq : q ≤ Big.card := by
    by_contra hlt
    push Not at hlt
    have hK : 1 ≤ K := by omega
    have hx : 1 ≤ q * D := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    have hBU : Big.card ≤ U.card := Finset.card_filter_le _ _
    have e1 : Big.card * R ≤ (q - 1) * R := Nat.mul_le_mul_right _ (by omega)
    have e2 : (q - 1) * R + R = R * q := by
      rw [Nat.mul_comm R q]; conv_rhs => rw [show q = (q - 1) + 1 by omega]
      ring
    have e3 : (U.card - Big.card) * (q * D - 1) ≤ (K - 1) * (q * D - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have e4 : (K - 1) * (q * D - 1) < R := by
      rw [hR, Nat.mul_assoc]
      calc (K - 1) * (q * D - 1) ≤ (K - 1) * (q * D) := Nat.mul_le_mul_left _ (by omega)
        _ < K * (q * D) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega
  obtain ⟨col, hcolB, hcolc⟩ := Finset.exists_subset_card_eq hBigq
  have hcolT : ∀ i ∈ col, col.card * D ≤ (T i).card := by
    intro i hi; rw [hcolc]; exact (Finset.mem_filter.1 (hcolB hi)).2
  obtain ⟨S, hS1, hS2⟩ := cnt_disjoint_subsets D T col hcolT
  refine ⟨col, hcolc, fun i hi => (Finset.mem_filter.1 (hcolB hi)).1, ?_⟩
  let g : ℕ → ℕ → ℕ := fun i c =>
    if h : (S i).card = D ∧ c < D then (S i).orderEmbOfFin h.1 ⟨c, h.2⟩ else 0
  have hg : ∀ i (hi : i ∈ col), ∀ c (hc : c < D), g i c = (S i).orderEmbOfFin (hS1 i hi).2 ⟨c, hc⟩ := by
    intro i hi c hc
    simp only [g, dif_pos (And.intro (hS1 i hi).2 hc)]
  refine ⟨g, ?_, ?_⟩
  · intro i hi c hc
    rw [hg i hi c hc]
    have hm := (hS1 i hi).1 (Finset.orderEmbOfFin_mem (S i) (hS1 i hi).2 ⟨c, hc⟩)
    have hm' : _ ∈ (Finset.range R).filter (fun k => i ∈ Col k) := hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm'
    exact hm'
  · intro i hi i' hi' c hc c' hc' heq
    rw [hg i hi c hc, hg i' hi' c' hc'] at heq
    have m1 := Finset.orderEmbOfFin_mem (S i) (hS1 i hi).2 ⟨c, hc⟩
    have m2 := Finset.orderEmbOfFin_mem (S i') (hS1 i' hi').2 ⟨c', hc'⟩
    by_cases hii : i = i'
    · subst hii
      refine ⟨rfl, ?_⟩
      have := (S i).orderEmbOfFin (hS1 i hi).2 |>.injective heq
      simpa using congrArg Fin.val this
    · exact absurd (heq ▸ m1) (Finset.disjoint_left.1 (hS2 i hi i' hi' hii) |> fun f h => f h m2)

end OTCX
end OnlineThreeColorBounds.LowerBound

set_option autoImplicit false

namespace OnlineThreeColorBounds.LowerBound
namespace OTCX

theorem sc_ampSize_pos (j : ℕ) : 1 ≤ ampSize j := by
  unfold ampSize
  have : 2 ≤ 2 ^ (j + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem sc_divW (P : Par) (x : ℕ) : x / P.W = x / P.B / P.R := by
  unfold Par.W; rw [Nat.div_div_eq_div_mul, Nat.mul_comm]

theorem sc_colIdx_take (hq : History) (v w : ℕ) (hv : v ≤ hq.length) :
    colIdx (hq.take v) w = ((Finset.range v).filter (fun u => w ∈ neighborsAt hq u)).card := by
  unfold colIdx
  have hl : (hq.take v).length = v := by simp; omega
  rw [hl]
  congr 1
  apply Finset.filter_congr
  intro u hu
  rw [neighborsAt_take _ _ _ (Finset.mem_range.1 hu)]

theorem sc_colIdx_lt (hq : History) (v v' w : ℕ) (hvv : v < v') (hv' : v' ≤ hq.length)
    (hw : w ∈ neighborsAt hq v) : colIdx (hq.take v) w < colIdx (hq.take v') w := by
  rw [sc_colIdx_take _ _ _ (by omega), sc_colIdx_take _ _ _ hv']
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨v, by simp [hvv, hw], by simp⟩
  · intro u; simp only [Finset.mem_filter, Finset.mem_range]; intro h; exact ⟨by omega, h.2⟩

theorem sc_colIdx_inj (hq : History) (v v' w : ℕ) (hv : v ≤ hq.length) (hv' : v' ≤ hq.length)
    (hw : w ∈ neighborsAt hq v) (hw' : w ∈ neighborsAt hq v')
    (he : colIdx (hq.take v) w = colIdx (hq.take v') w) : v = v' := by
  rcases lt_trichotomy v v' with h | h | h
  · have := sc_colIdx_lt hq v v' w h hv' hw; omega
  · exact h
  · have := sc_colIdx_lt hq v' v w h hv hw'; omega

theorem sc_fin3 : ∀ a b : Fin 3, a ≠ b → -(a + b) ≠ a ∧ -(a + b) ≠ b := by decide

theorem sc_fin3' : ∀ a : Fin 3, a + 1 ≠ a ∧ a + 2 ≠ a ∧ a + 1 ≠ a + 2 := by decide

theorem sc_bool (p q r : Bool) (x y : Fin 3) (hxy : x ≠ y) (hpq : p ≠ q) :
    (if p = r then x else y) ≠ (if q = r then x else y) := by
  cases p <;> cases q <;> cases r <;> simp at hpq ⊢ <;> first | exact hxy | exact hxy.symm

theorem sc_bool' (p q : Bool) (a : Fin 3) (hpq : p ≠ q) :
    (if p then a + 1 else a + 2) ≠ (if q then a + 1 else a + 2) := by
  have := sc_fin3' a
  cases p <;> cases q <;> simp at hpq ⊢

theorem sc_block_lt (P : Par) (hq ht : History) (st : SimSt) (hI : InvG P hq ht st) (b : ℕ)
    (hb : b < ht.length) : b / P.W < hq.length ∧ 0 < P.W := by
  rw [hI.len] at hb
  have hW : 0 < P.W := by
    rcases Nat.eq_zero_or_pos P.W with h | h
    · rw [h] at hb; simp at hb
    · exact h
  exact ⟨Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hb), hW⟩

theorem invG_colorable (P : Par) (hP : ParOK P) (hq ht : History) (st : SimSt)
    (hI : InvG P hq ht st) (hc : (historyGraph hq).Colorable 3) :
    (historyGraph ht).Colorable 3 := by
  classical
  obtain ⟨φ⟩ := hc
  let φ' : ℕ → Fin 3 := fun w => if h : w < hq.length then φ ⟨w, h⟩ else 0
  have hφ : ∀ w v, v < hq.length → w ∈ neighborsAt hq v → φ' w ≠ φ' v := by
    intro w v hv hw
    have hwv : w < v := Finset.mem_range.1 (hI.qnbr v hv hw)
    have hadj : (historyGraph hq).Adj ⟨w, by omega⟩ ⟨v, hv⟩ := by
      show _ ∧ _
      refine ⟨fun h => by simp [Fin.ext_iff] at h; omega, ?_⟩
      simp only [min_eq_left hwv.le, max_eq_right hwv.le]
      exact hw
    have := φ.valid hadj
    simp only [φ', dif_pos (show w < hq.length by omega), dif_pos hv]
    exact this
  let U : ℕ → ℕ → ℕ → Prop := fun k v u => v < hq.length ∧ k / P.R ∈ neighborsAt hq v ∧
      u ∈ st.cn (k / P.R) (colIdx (hq.take v) (k / P.R)) ∧ u / P.B = k
  have huniq : ∀ k v u v' u', U k v u → U k v' u' → v = v' ∧ u = u' := by
    rintro k v u v' u' ⟨hv, hn, hu, hk⟩ ⟨hv', hn', hu', hk'⟩
    obtain ⟨hc, rfl⟩ := hI.cn_inj _ _ _ _ _ hu hu' (by rw [hk, hk'])
    exact ⟨sc_colIdx_inj hq v v' _ hv.le hv'.le hn hn' hc, rfl⟩
  let f : ℕ → Bool → Fin 3 := fun k bit =>
    if h : ∃ v u, U k v u then
      (if bit = st.sd h.choose_spec.choose then φ' h.choose else -(φ' (k / P.R) + φ' h.choose))
    else (if bit then φ' (k / P.R) + 1 else φ' (k / P.R) + 2)
  have hf_used : ∀ k v u bit, U k v u →
      f k bit = (if bit = st.sd u then φ' v else -(φ' (k / P.R) + φ' v)) := by
    intro k v u bit hU
    have hex : ∃ v u, U k v u := ⟨v, u, hU⟩
    obtain ⟨e1, e2⟩ := huniq k _ _ v u hex.choose_spec.choose_spec hU
    simp only [f, dif_pos hex]
    rw [e2, e1]
  have hf_unused : ∀ k bit, ¬ (∃ v u, U k v u) →
      f k bit = (if bit then φ' (k / P.R) + 1 else φ' (k / P.R) + 2) := by
    intro k bit hn
    simp only [f, dif_neg hn]
  have hf_ne : ∀ k bit, f k bit ≠ φ' (k / P.R) := by
    intro k bit
    by_cases hex : ∃ v u, U k v u
    · obtain ⟨v, u, hU⟩ := hex
      rw [hf_used k v u bit hU]
      have hne : φ' (k / P.R) ≠ φ' v := hφ _ _ hU.1 hU.2.1
      split_ifs
      · exact hne.symm
      · exact (sc_fin3 _ _ hne).1
    · rw [hf_unused k bit hex]
      have := sc_fin3' (φ' (k / P.R))
      split_ifs
      · exact this.1
      · exact this.2.1
  have key : ∀ a b : ℕ, b < ht.length → a ∈ neighborsAt ht b →
      f (a / P.B) (st.sd a) ≠ f (b / P.B) (st.sd b) := by
    intro a b hb ha
    obtain ⟨_, h1 | ⟨hn, hcn⟩⟩ := hI.edge b hb a ha
    · obtain ⟨hk, hs⟩ := h1
      rw [hk]
      by_cases hex : ∃ v u, U (b / P.B) v u
      · obtain ⟨v, u, hU⟩ := hex
        rw [hf_used _ v u _ hU, hf_used _ v u _ hU]
        have hne : φ' (b / P.B / P.R) ≠ φ' v := hφ _ _ hU.1 hU.2.1
        exact sc_bool _ _ _ _ _ (fun h => (sc_fin3 _ _ hne).2 h.symm) hs
      · rw [hf_unused _ _ hex, hf_unused _ _ hex]
        exact sc_bool' _ _ _ hs
    · obtain ⟨hv, _⟩ := sc_block_lt P hq ht st hI b hb
      have hU : U (a / P.B) (b / P.W) a := by
        refine ⟨hv, ?_, ?_, rfl⟩
        · rw [← sc_divW]; exact hn
        · rw [← sc_divW]; exact hcn
      rw [hf_used _ _ _ _ hU, if_pos rfl]
      have := hf_ne (b / P.B) (st.sd b)
      rw [← sc_divW] at this
      exact fun h => this h.symm
  refine ⟨SimpleGraph.Coloring.mk (fun x => f (x.val / P.B) (st.sd x.val)) ?_⟩
  intro x y hxy
  obtain ⟨hne, hmin⟩ := hxy
  have hne' : x.val ≠ y.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hne' with h | h
  · rw [min_eq_left h.le, max_eq_right h.le] at hmin
    exact key _ _ y.isLt hmin
  · rw [min_eq_right h.le, max_eq_left h.le] at hmin
    exact (key _ _ x.isLt hmin).symm

theorem invG_postDegree (P : Par) (hP : ParOK P) (hq ht : History) (st : SimSt)
    (hI : InvG P hq ht st) : ∀ v, postDegree ht v ≤ P.W + P.B := by
  classical
  intro x
  have hB : 0 < P.B := sc_ampSize_pos P.j
  let w := x.val / P.W
  let Vs := (Finset.range hq.length).filter
    (fun v => w ∈ neighborsAt hq v ∧ x.val ∈ st.cn w (colIdx (hq.take v) w))
  have hVs : Vs.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Vs, Finset.mem_filter, Finset.mem_range] at ha hb
    obtain ⟨hc, -⟩ := hI.cn_inj _ _ _ _ _ ha.2.2 hb.2.2 rfl
    exact sc_colIdx_inj hq a b w ha.1.le hb.1.le ha.2.1 hb.2.1 hc
  let T := Finset.Ico (x.val / P.B * P.B) (x.val / P.B * P.B + P.B) ∪
    Vs.biUnion (fun v => Finset.Ico (v * P.W) (v * P.W + P.W))
  have hT : T.card ≤ P.W + P.B := by
    refine le_trans (Finset.card_union_le _ _) ?_
    rw [Nat.card_Ico]
    have h1 := Finset.card_biUnion_le (s := Vs) (t := fun v => Finset.Ico (v * P.W) (v * P.W + P.W))
    have hsum : ∑ v ∈ Vs, (Finset.Ico (v * P.W) (v * P.W + P.W)).card = Vs.card * P.W := by
      simp [Nat.card_Ico]
    have h3 : Vs.card * P.W ≤ 1 * P.W := Nat.mul_le_mul_right _ hVs
    omega
  unfold postDegree
  refine le_trans (Finset.card_le_card_of_injOn Fin.val ?_ ?_) hT
  · intro y hy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hy
    obtain ⟨hxy, hadj⟩ := hy
    obtain ⟨_, hmin⟩ := hadj
    rw [min_eq_left hxy.le, max_eq_right hxy.le] at hmin
    obtain ⟨_, h1 | ⟨hn, hcn⟩⟩ := hI.edge y.val y.isLt x.val hmin
    · apply Finset.mem_union_left
      rw [Finset.mem_Ico, h1.1]
      exact ⟨Nat.div_mul_le_self _ _, Nat.lt_div_mul_add hB⟩
    · apply Finset.mem_union_right
      obtain ⟨hv, hW⟩ := sc_block_lt P hq ht st hI y.val y.isLt
      rw [Finset.mem_biUnion]
      refine ⟨y.val / P.W, ?_, ?_⟩
      · simp only [Vs, Finset.mem_filter, Finset.mem_range]
        exact ⟨hv, hn, hcn⟩
      · rw [Finset.mem_Ico]
        exact ⟨Nat.div_mul_le_self _ _, Nat.lt_div_mul_add hW⟩
  · intro a _ b _ h
    exact Fin.ext h

end OTCX
end OnlineThreeColorBounds.LowerBound

set_option autoImplicit false

namespace OnlineThreeColorBounds.LowerBound
namespace OTCX

theorem ss_ampSize_pos (j : ℕ) : 1 ≤ ampSize j := by
  unfold ampSize
  have : 2 ≤ 2 ^ (j + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem ss_colsOf_append (h e : History) (S : Finset ℕ) (hS : ∀ z ∈ S, z < h.length) :
    colsOf (h ++ e) S = colsOf h S := by
  unfold colsOf
  apply Finset.biUnion_congr rfl
  intro z hz; exact colorsAt_append_lt h e z (hS z hz)

theorem ss_colsOf_mono (h : History) (S T : Finset ℕ) (hST : S ⊆ T) : colsOf h S ⊆ colsOf h T :=
  Finset.biUnion_subset_biUnion_of_subset_left _ hST

theorem ss_colsOf_sub_all (h : History) (S : Finset ℕ) : colsOf h S ⊆ allColors h := by
  intro c hc
  obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.1 hc
  exact colorsAt_subset_allColors h z hz

theorem ss_ext_eq {t : ℕ} {h h' : History} (he : Ext t h h') : ∃ e, h' = h ++ e := by
  obtain ⟨e, he, _⟩ := he; exact ⟨e, he⟩

theorem ss_ext_len {t : ℕ} {h h' : History} (he : Ext t h h') : h.length ≤ h'.length := by
  obtain ⟨e, rfl⟩ := ss_ext_eq he; simp

theorem ss_div_eq (a i B z : ℕ) (h1 : a * B + i * B ≤ z) (h2 : z < a * B + (i + 1) * B) :
    z / B = a + i := by
  apply Nat.div_eq_of_lt_le
  · rw [add_mul]; exact h1
  · rw [Nat.succ_mul] at h2; rw [Nat.succ_mul, add_mul]; omega

theorem ss_copy_of (m R B y : ℕ) (hB : 0 < B) (h1 : m ≤ y) (h2 : y < m + R * B) :
    ∃ i < R, m + i * B ≤ y ∧ y < m + (i + 1) * B := by
  refine ⟨(y - m) / B, ?_, ?_, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul hB]; omega
  · have := Nat.div_mul_le_self (y - m) B; omega
  · have := Nat.lt_div_mul_add (a := y - m) hB
    rw [Nat.succ_mul]; omega

theorem ss_ext_single {t : ℕ} (h : History) (s x : Finset ℕ) (hs : s ⊆ Finset.range h.length)
    (hx : LegalResponse t h s x) : Ext t h (h ++ [(s, x)]) := by
  refine ⟨[(s, x)], rfl, fun i hi1 hi2 => ?_⟩
  simp at hi2
  have : i = h.length := by omega
  subst this
  rw [neighborsAt_append_self, colorsAt_append_self, List.take_left' rfl]
  exact ⟨hs, hx⟩

structure CopSpec (t j : ℕ) (E : Finset ℕ) (h : History) (k : ℕ)
    (L : List (Finset ℕ × Finset ℕ)) (h' : History) : Prop where
  llen : L.length = k
  len : h'.length = h.length + k * ampSize j
  cover : ∀ i < k, (L.getD i (∅, ∅)).1 ∪ (L.getD i (∅, ∅)).2 =
    Finset.Ico (h.length + i * ampSize j) (h.length + (i + 1) * ampSize j)
  disj : ∀ i < k, Disjoint (L.getD i (∅, ∅)).1 (L.getD i (∅, ∅)).2
  nbr : ∀ i < k, ∀ y ∈ Finset.Ico (h.length + i * ampSize j) (h.length + (i + 1) * ampSize j),
    ∃ T : Finset ℕ, neighborsAt h' y = E ∪ T ∧ T ⊆ Finset.Ico (h.length + i * ampSize j) y ∧
      ∀ x ∈ T, (x ∈ (L.getD i (∅, ∅)).1 ↔ y ∈ (L.getD i (∅, ∅)).2)
  cols : ∀ i < k, t + j * ((t + 1) / 2) ≤ (colsOf h' (L.getD i (∅, ∅)).1).card

theorem ss_copies_spec (t j : ℕ) (E : Finset ℕ) :
    ∀ (k : ℕ) (h : History), E ⊆ Finset.range h.length →
      (copies j E k).AO t h (fun L h' => CopSpec t j E h k L h')
  | 0, h, _ => by
    show CopSpec t j E h 0 [] h
    exact ⟨rfl, by simp, fun i hi => by omega, fun i hi => by omega, fun i hi => by omega,
      fun i hi => by omega⟩
  | k + 1, h, hE => by
    rw [copies, Prog.AO_bind]
    refine Prog.AO_mono (ss_copies_spec t j E k h hE) (fun L h1 hext1 hc => ?_)
    have hE1 : E ⊆ Finset.range h1.length :=
      hE.trans (Finset.range_subset_range.2 (ss_ext_len hext1))
    rw [Prog.AO_bind]
    refine Prog.AO_mono (amp_spec t E j h1 hE1) (fun io h2 hext2 ha => ?_)
    show CopSpec t j E h (k + 1) (L ++ [io]) h2
    obtain ⟨e, rfl⟩ := ss_ext_eq hext2
    have hl := hc.llen
    have hlen1 := hc.len
    have hlen2 := ha.len
    have gL : ∀ i < k, (L ++ [io]).getD i (∅, ∅) = L.getD i (∅, ∅) := fun i hi =>
      List.getD_append _ _ _ _ (by omega)
    have gk : (L ++ [io]).getD k (∅, ∅) = io := by
      rw [List.getD_append_right _ _ _ _ (by omega)]; simp [hl]
    have hB : (k + 1) * ampSize j = k * ampSize j + ampSize j := Nat.succ_mul _ _
    have rng : ∀ i < k, h.length + (i + 1) * ampSize j ≤ h1.length := fun i hi => by
      rw [hlen1]; have := Nat.mul_le_mul_right (ampSize j) (show i + 1 ≤ k by omega); omega
    refine ⟨by simp [hl], ?_, ?_, ?_, ?_, ?_⟩
    · rw [hlen2, hlen1, hB]; omega
    · intro i hi
      rcases Nat.lt_or_ge i k with hik | hik
      · rw [gL i hik]; exact hc.cover i hik
      · have : i = k := by omega
        subst this; rw [gk, ha.cover, hlen2, hlen1, hB]; congr 1; omega
    · intro i hi
      rcases Nat.lt_or_ge i k with hik | hik
      · rw [gL i hik]; exact hc.disj i hik
      · have : i = k := by omega
        subst this; rw [gk]; exact ha.disj
    · intro i hi y hy
      rcases Nat.lt_or_ge i k with hik | hik
      · rw [gL i hik]
        obtain ⟨T, hT1, hT2, hT3⟩ := hc.nbr i hik y hy
        have hy' : y < h1.length := by
          have := rng i hik; simp only [Finset.mem_Ico] at hy; omega
        exact ⟨T, by rw [neighborsAt_append_lt _ _ _ hy', hT1], hT2, hT3⟩
      · have : i = k := by omega
        subst this; rw [gk]
        have hy' : y ∈ Finset.Ico h1.length (h1 ++ e).length := by
          simp only [Finset.mem_Ico] at hy ⊢; rw [hlen2, hlen1]; rw [hB] at hy; omega
        obtain ⟨T, hT1, hT2, hT3⟩ := ha.nbr y hy'
        refine ⟨T, hT1, ?_, hT3⟩
        rw [hlen1] at hT2; exact hT2
    · intro i hi
      rcases Nat.lt_or_ge i k with hik | hik
      · rw [gL i hik, ss_colsOf_append]
        · exact hc.cols i hik
        · intro z hz
          have := hc.cover i hik
          have hz' : z ∈ Finset.Ico (h.length + i * ampSize j) (h.length + (i + 1) * ampSize j) := by
            rw [← this]; exact Finset.mem_union_left _ hz
          have := rng i hik; simp only [Finset.mem_Ico] at hz'; omega
      · have : i = k := by omega
        subst this; rw [gk]; exact ha.cols

theorem ss_card_le_postDegree (h : History) (v : Fin h.length) (T : Finset ℕ)
    (hT : ∀ u ∈ T, v.val < u ∧ u < h.length ∧ v.val ∈ neighborsAt h u) :
    T.card ≤ postDegree h v := by
  classical
  unfold postDegree
  have hpos : 0 < h.length := Fin.pos v
  refine Finset.card_le_card_of_injOn
    (fun u => (⟨min u (h.length - 1), by omega⟩ : Fin h.length)) ?_ ?_
  · intro u hu
    obtain ⟨h1, h2, h3⟩ := hT u (by simpa using hu)
    have hmin : min u (h.length - 1) = u := by omega
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨by simp only [hmin]; exact h1, ?_⟩
    refine ⟨?_, ?_⟩
    · intro he; rw [Fin.ext_iff] at he; simp only [hmin] at he; omega
    · simp only [hmin]; rw [min_eq_left h1.le, max_eq_right h1.le]; exact h3
  · intro a ha b hb hab
    have ha' := hT a (by simpa using ha)
    have hb' := hT b (by simpa using hb)
    simp only [Fin.mk.injEq] at hab; omega

theorem ss_colIdx_lt (P : Par) (hq : History) (s x0 : Finset ℕ) (hf : History)
    (hqn : ∀ v < hq.length, neighborsAt hq v ⊆ Finset.range v)
    (hs : s ⊆ Finset.range hq.length) (hfe : ∃ e, hf = hq ++ [(s, x0)] ++ e)
    (hdeg : ∀ v, postDegree hf v ≤ P.D) : ∀ w ∈ s, colIdx hq w < P.D := by
  intro w hw
  obtain ⟨e, rfl⟩ := hfe
  have hwq : w < hq.length := Finset.mem_range.1 (hs hw)
  have hlen : hq.length < (hq ++ [(s, x0)] ++ e).length := by simp
  let T := insert hq.length ((Finset.range hq.length).filter (fun u => w ∈ neighborsAt hq u))
  have hT : T.card = colIdx hq w + 1 := by
    unfold colIdx; rw [Finset.card_insert_of_notMem]; simp
  have := ss_card_le_postDegree (hq ++ [(s, x0)] ++ e) ⟨w, by omega⟩ T (by
    intro u hu
    rcases Finset.mem_insert.1 hu with rfl | hu
    · refine ⟨hwq, hlen, ?_⟩
      show w ∈ _
      rw [neighborsAt_append_lt (hq ++ [(s, x0)]) e _ (by simp), neighborsAt_append_self]
      exact hw
    · obtain ⟨hu1, hu2⟩ := Finset.mem_filter.1 hu
      have hu1' := Finset.mem_range.1 hu1
      refine ⟨Finset.mem_range.1 (hqn u hu1' hu2), by simp; omega, ?_⟩
      show w ∈ _
      rw [neighborsAt_append_lt (hq ++ [(s, x0)]) e _ (by simp; omega),
        neighborsAt_append_lt _ _ _ hu1']; exact hu2)
  have := hdeg ⟨w, by omega⟩
  omega

theorem ss_W_pos (P : Par) (hP : ParOK P) : 0 < P.W := by
  unfold Par.W Par.R Par.B
  have := ss_ampSize_pos P.j
  have := hP.K_pos; have := hP.q_pos; have := hP.D_pos
  positivity

theorem ss_lt_of_div_lt (W x n : ℕ) (hW : 0 < W) (h : x / W < n) : x < n * W :=
  (Nat.div_lt_iff_lt_mul hW).1 h

theorem ss_extSet_sub (P : Par) (hP : ParOK P) (hq ht : History) (st : SimSt) (s : Finset ℕ)
    (hI : InvG P hq ht st) (hs : s ⊆ Finset.range hq.length) :
    extSet hq st s ⊆ Finset.range ht.length := by
  intro x hx
  obtain ⟨w, hw, hxw⟩ := Finset.mem_biUnion.1 hx
  have h1 := (hI.cn_sub w _ x hxw).1
  have hwq := Finset.mem_range.1 (hs hw)
  rw [Finset.mem_range, hI.len]
  exact ss_lt_of_div_lt _ _ _ (ss_W_pos P hP) (by omega)

theorem ss_mem_unionFst (L : List (Finset ℕ × Finset ℕ)) (z : ℕ) :
    z ∈ unionFst L ↔ ∃ k < L.length, z ∈ (L.getD k (∅, ∅)).1 := by
  induction L with
  | nil => simp [unionFst]
  | cons p L ih =>
    have : unionFst (p :: L) = p.1 ∪ unionFst L := rfl
    rw [this, Finset.mem_union, ih]
    constructor
    · rintro (h | ⟨k, hk, hz⟩)
      · exact ⟨0, by simp, by simpa using h⟩
      · exact ⟨k + 1, by simp; omega, by simpa using hz⟩
    · rintro ⟨k, hk, hz⟩
      cases k with
      | zero => left; simpa using hz
      | succ k => right; exact ⟨k, by simp at hk; omega, by simpa using hz⟩

theorem ss_copy_unique (m B i k z : ℕ) (h1 : m + i * B ≤ z) (h2 : z < m + (i + 1) * B)
    (h3 : m + k * B ≤ z) (h4 : z < m + (k + 1) * B) : i = k := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := Nat.mul_le_mul_right B (show i + 1 ≤ k by omega); omega
  · have := Nat.mul_le_mul_right B (show k + 1 ≤ i by omega); omega

theorem ss_sd_copy {t j : ℕ} {E : Finset ℕ} {h : History} {k : ℕ}
    {L : List (Finset ℕ × Finset ℕ)} {h' : History} (hc : CopSpec t j E h k L h')
    (i : ℕ) (hi : i < k) (z : ℕ)
    (hz : z ∈ Finset.Ico (h.length + i * ampSize j) (h.length + (i + 1) * ampSize j)) :
    z ∈ unionFst L ↔ z ∈ (L.getD i (∅, ∅)).1 := by
  rw [ss_mem_unionFst]
  constructor
  · rintro ⟨k', hk', hz'⟩
    have hk'' : k' < k := hc.llen ▸ hk'
    have hzk : z ∈ Finset.Ico (h.length + k' * ampSize j) (h.length + (k' + 1) * ampSize j) := by
      rw [← hc.cover k' hk'']; exact Finset.mem_union_left _ hz'
    simp only [Finset.mem_Ico] at hz hzk
    have := ss_copy_unique _ _ _ _ _ hz.1 hz.2 hzk.1 hzk.2
    subst this; exact hz'
  · intro h1; exact ⟨i, hc.llen ▸ hi, h1⟩

theorem ss_mW (P : Par) (hq : History) : hq.length * P.W = (hq.length * P.R) * P.B := by
  unfold Par.W; ring

theorem ss_newInvG (P : Par) (hP : ParOK P) (hq ht : History) (st : SimSt) (s x : Finset ℕ)
    (hI : InvG P hq ht st) (hs : s ⊆ Finset.range hq.length)
    (L : List (Finset ℕ × Finset ℕ)) (h1 : History) (hext : Ext P.t ht h1)
    (hc : CopSpec P.t P.j (extSet hq st s) ht P.R L h1)
    (sel : Option (Finset ℕ × (ℕ → ℕ → ℕ)))
    (hsel : ∀ col f, sel = some (col, f) → GoodSel P ht.length h1 col f) :
    InvG P (hq ++ [(s, x)]) h1 (newSt P st hq.length ht.length L sel) := by
  have hW := ss_W_pos P hP
  have hm : ht.length = hq.length * P.W := hI.len
  have hWRB : P.W = P.R * P.B := rfl
  have hBj : P.B = ampSize P.j := rfl
  have hB := ss_ampSize_pos P.j
  have hlen1 : h1.length = ht.length + P.W := by rw [hc.len, hWRB, hBj]
  obtain ⟨e, rfl⟩ := ss_ext_eq hext
  have hql : (hq ++ [(s, x)]).length = hq.length + 1 := by simp
  have hdivblock : ∀ u, ht.length ≤ u → u < ht.length + P.W → u / P.W = hq.length := by
    intro u h1 h2
    apply Nat.div_eq_of_lt_le
    · rw [← hm]; exact h1
    · rw [Nat.succ_mul, ← hm]; exact h2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hlen1, hql, hm]; ring
  · intro v hv
    rw [hql] at hv
    rcases Nat.lt_or_ge v hq.length with hv' | hv'
    · rw [neighborsAt_append_lt _ _ _ hv']; exact hI.qnbr v hv'
    · have : v = hq.length := by omega
      subst this; rw [neighborsAt_append_self]; exact hs
  · intro y hy x hx
    rcases Nat.lt_or_ge y ht.length with hy' | hy'
    ·
      rw [neighborsAt_append_lt _ _ _ hy'] at hx
      obtain ⟨hxy, hcase⟩ := hI.edge y hy' x hx
      refine ⟨hxy, ?_⟩
      have hyW : y / P.W < hq.length := by rw [Nat.div_lt_iff_lt_mul hW, ← hm]; exact hy'
      have hxW : x / P.W ≤ y / P.W := Nat.div_le_div_right hxy.le
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        refine ⟨h1, ?_⟩
        simp only [newSt, show ¬ ht.length ≤ x by omega, show ¬ ht.length ≤ y by omega, if_false]
        exact h2
      · right
        rw [neighborsAt_append_lt _ _ _ hyW, List.take_append_of_le_length (by omega)]
        refine ⟨h1, ?_⟩
        simp only [newSt, show x / P.W ≠ hq.length by omega, if_false]
        exact h2
    ·
      have hy2 : y < ht.length + P.R * ampSize P.j := by rw [← hBj, ← hWRB, ← hlen1]; exact hy
      obtain ⟨i, hi, hyi1, hyi2⟩ := ss_copy_of ht.length P.R (ampSize P.j) y hB hy' hy2
      obtain ⟨T, hT1, hT2, hT3⟩ := hc.nbr i hi y (Finset.mem_Ico.2 ⟨hyi1, hyi2⟩)
      rw [hT1] at hx
      rcases Finset.mem_union.1 hx with hxE | hxT
      · obtain ⟨w, hw, hxw⟩ := Finset.mem_biUnion.1 hxE
        have hxw' := (hI.cn_sub w _ x hxw).1
        have hwq := Finset.mem_range.1 (hs hw)
        have hxm : x < ht.length := by rw [hm]; exact ss_lt_of_div_lt _ _ _ hW (by omega)
        refine ⟨by omega, Or.inr ?_⟩
        have hyW : y / P.W = hq.length := hdivblock y hy' (by rw [hWRB, hBj]; omega)
        rw [hyW, neighborsAt_append_self, List.take_left' rfl, hxw']
        refine ⟨hw, ?_⟩
        simp only [newSt, show w ≠ hq.length by omega, if_false]
        exact hxw
      · have hxT' := Finset.mem_Ico.1 (hT2 hxT)
        refine ⟨hxT'.2, Or.inl ⟨?_, ?_⟩⟩
        · have ha : (hq.length * P.R) * ampSize P.j = ht.length := by rw [← hBj, ← ss_mW, hm]
          rw [hBj, ss_div_eq (hq.length * P.R) i (ampSize P.j) x (by rw [ha]; omega)
              (by rw [ha]; omega),
            ss_div_eq (hq.length * P.R) i (ampSize P.j) y (by rw [ha]; omega) (by rw [ha]; omega)]
        · simp only [newSt, show ht.length ≤ x by omega, show ht.length ≤ y by omega, if_true]
          rw [ne_eq, decide_eq_decide, ss_sd_copy hc i hi x (Finset.mem_Ico.2 ⟨hxT'.1, by omega⟩),
            ss_sd_copy hc i hi y (Finset.mem_Ico.2 ⟨hyi1, hyi2⟩)]
          have hyc : y ∈ (L.getD i (∅, ∅)).1 ∪ (L.getD i (∅, ∅)).2 := by
            rw [hc.cover i hi]; exact Finset.mem_Ico.2 ⟨hyi1, hyi2⟩
          have hd := hc.disj i hi
          have h3 := hT3 x hxT
          by_cases hy1 : y ∈ (L.getD i (∅, ∅)).1
          · have : y ∉ (L.getD i (∅, ∅)).2 := Finset.disjoint_left.1 hd hy1
            tauto
          · have : y ∈ (L.getD i (∅, ∅)).2 := by
              rcases Finset.mem_union.1 hyc with h | h
              · exact absurd h hy1
              · exact h
            tauto
  · intro w c u hu
    by_cases hwv : w = hq.length
    · subst hwv
      rcases sel with _ | ⟨col, f⟩
      · simp [newSt] at hu
      · have hg := hsel col f rfl
        simp only [newSt, if_true] at hu
        split_ifs at hu with hcD
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
          obtain ⟨h1, h2, _⟩ := hg.2.1 i hi c hcD
          exact ⟨hdivblock _ h1 h2, hcD⟩
        · simp at hu
    · simp only [newSt, hwv, if_false] at hu
      exact hI.cn_sub w c u hu
  · intro w c c' u u' hu hu' huu
    by_cases hwv : w = hq.length
    · subst hwv
      rcases sel with _ | ⟨col, f⟩
      · simp [newSt] at hu
      · have hg := hsel col f rfl
        simp only [newSt, if_true] at hu hu'
        split_ifs at hu hu' with hcD hcD'
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
          obtain ⟨i', hi', rfl⟩ := Finset.mem_image.1 hu'
          obtain ⟨rfl, rfl⟩ := hg.2.2 i hi i' hi' c hcD c' hcD' huu
          exact ⟨rfl, rfl⟩
        all_goals simp at hu hu'
    · simp only [newSt, hwv, if_false] at hu hu'
      exact hI.cn_inj w c c' u u' hu hu' huu

theorem ss_exists_goodSel (P : Par) (hP : ParOK P) (hq ht : History) (E : Finset ℕ)
    (L : List (Finset ℕ × Finset ℕ)) (h1 : History)
    (hm : ht.length = hq.length * P.W) (hc : CopSpec P.t P.j E ht P.R L h1)
    (hK : colorCount h1 < P.K) : ∃ col sel, GoodSel P ht.length h1 col sel := by
  classical
  set m := ht.length with hmdef
  set B := ampSize P.j with hBdef
  have hBj : P.B = B := rfl
  have hWRB : P.W = P.R * B := rfl
  let Col : ℕ → Finset ℕ := fun k => colsOf h1 (Finset.Ico (m + k * B) (m + (k + 1) * B))
  obtain ⟨col, hcard, -, g, hg1, hg2⟩ := select_colors P.K P.q P.D P.R rfl hP.q_pos hP.D_pos
    (allColors h1) hK Col (by
      intro k hk
      refine ⟨ss_colsOf_sub_all _ _, ?_⟩
      calc P.q ≤ P.t + P.j * ((P.t + 1) / 2) := hP.enough
        _ ≤ (colsOf h1 (L.getD k (∅, ∅)).1).card := hc.cols k hk
        _ ≤ (Col k).card := by
          apply Finset.card_le_card; apply ss_colsOf_mono
          rw [← hc.cover k hk]; exact Finset.subset_union_left)
  let sel : ℕ → ℕ → ℕ := fun i c =>
    if h : ∃ z ∈ Finset.Ico (m + g i c * B) (m + (g i c + 1) * B), i ∈ colorsAt h1 z
    then h.choose else 0
  have hsel : ∀ i ∈ col, ∀ c < P.D, sel i c ∈ Finset.Ico (m + g i c * B) (m + (g i c + 1) * B) ∧
      i ∈ colorsAt h1 (sel i c) := by
    intro i hi c hc
    have hex : ∃ z ∈ Finset.Ico (m + g i c * B) (m + (g i c + 1) * B), i ∈ colorsAt h1 z := by
      have := (hg1 i hi c hc).2
      obtain ⟨z, hz, hz'⟩ := Finset.mem_biUnion.1 this
      exact ⟨z, hz, hz'⟩
    simp only [sel, dif_pos hex]
    exact hex.choose_spec
  have ha : (hq.length * P.R) * B = m := by rw [hm, hWRB]; ring
  have hdiv : ∀ i ∈ col, ∀ c < P.D, sel i c / P.B = hq.length * P.R + g i c := by
    intro i hi c hc
    have := Finset.mem_Ico.1 (hsel i hi c hc).1
    rw [hBj]; exact ss_div_eq _ _ _ _ (by rw [ha]; omega) (by rw [ha]; omega)
  refine ⟨col, sel, hcard, ?_, ?_⟩
  · intro i hi c hc
    have h1 := Finset.mem_Ico.1 (hsel i hi c hc).1
    have hgR : g i c + 1 ≤ P.R := (hg1 i hi c hc).1
    have := Nat.mul_le_mul_right B hgR
    refine ⟨by omega, ?_, (hsel i hi c hc).2⟩
    rw [hWRB]; omega
  · intro i hi i' hi' c hc c' hc' heq
    rw [hdiv i hi c hc, hdiv i' hi' c' hc'] at heq
    exact hg2 i hi i' hi' c hc c' hc' (by omega)

theorem ss_newInv (P : Par) (hP : ParOK P) (hq ht : History) (st : SimSt) (s : Finset ℕ)
    (hI : Inv P hq ht st) (hs : s ⊆ Finset.range hq.length)
    (hcolD : ∀ w ∈ s, colIdx hq w < P.D)
    (L : List (Finset ℕ × Finset ℕ)) (h1 : History) (hext : Ext P.t ht h1)
    (hc : CopSpec P.t P.j (extSet hq st s) ht P.R L h1)
    (col : Finset ℕ) (f : ℕ → ℕ → ℕ) (hg : GoodSel P ht.length h1 col f) :
    LegalResponse P.q hq s col ∧
      Inv P (hq ++ [(s, col)]) h1 (newSt P st hq.length ht.length L (some (col, f))) := by
  have hW := ss_W_pos P hP
  have hm : ht.length = hq.length * P.W := hI.g.len
  have hWRB : P.W = P.R * P.B := rfl
  have hBj : P.B = ampSize P.j := rfl
  have hB := ss_ampSize_pos P.j
  have hD := hP.D_pos

  have hcn_lt : ∀ w < hq.length, ∀ c, ∀ u ∈ st.cn w c, u < ht.length := by
    intro w hw c u hu
    have := (hI.g.cn_sub w c u hu).1
    rw [hm]; exact ss_lt_of_div_lt _ _ _ hW (by omega)
  have hlegal : LegalResponse P.q hq s col := by
    refine ⟨hg.1, ?_⟩
    intro w hw
    rw [Finset.disjoint_left]
    intro i hi hiw
    have hwq := Finset.mem_range.1 (hs hw)
    have hcD := hcolD w hw
    obtain ⟨u, hu, hiu⟩ := Finset.mem_biUnion.1 (hI.col w hwq _ hcD hiw)
    obtain ⟨hy1, hy2, hiy⟩ := hg.2.1 i hi 0 hD
    set y := f i 0
    have hy2' : y < ht.length + P.R * ampSize P.j := by rw [← hBj, ← hWRB]; exact hy2
    obtain ⟨k, hk, hyk1, hyk2⟩ := ss_copy_of ht.length P.R (ampSize P.j) y hB hy1 hy2'
    obtain ⟨T, hT1, -, -⟩ := hc.nbr k hk y (Finset.mem_Ico.2 ⟨hyk1, hyk2⟩)
    have huE : u ∈ neighborsAt h1 y := by
      rw [hT1]; exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨w, hw, hu⟩)
    obtain ⟨e, he, hleg⟩ := hext
    have hylen : y < h1.length := by
      rw [hc.len]; rw [Nat.succ_mul] at hyk2
      have := Nat.mul_le_mul_right (ampSize P.j) (show k + 1 ≤ P.R by omega)
      rw [Nat.succ_mul] at this; omega
    have hl := (hleg y hy1 hylen).2.2 u huE
    have hult := hcn_lt w hwq _ u hu
    rw [colorsAt_take _ _ _ (by omega), he, colorsAt_append_lt _ _ _ hult, ← he] at hl
    exact Finset.disjoint_left.1 hl hiy hiu
  refine ⟨hlegal, ⟨ss_newInvG P hP hq ht st s col hI.g hs L h1 hext hc (some (col, f))
    (fun c' f' h => by cases h; exact hg), ?_, ?_, hext.legal hI.legt⟩⟩
  · intro w hw c hc
    simp only [List.length_append, List.length_singleton] at hw
    rcases Nat.lt_or_ge w hq.length with hw' | hw'
    · rw [colorsAt_append_lt _ _ _ hw']
      simp only [newSt, show w ≠ hq.length by omega, if_false]
      obtain ⟨e, he, -⟩ := hext
      intro i hi
      obtain ⟨u, hu, hiu⟩ := Finset.mem_biUnion.1 (hI.col w hw' c hc hi)
      refine Finset.mem_biUnion.2 ⟨u, hu, ?_⟩
      rw [he, colorsAt_append_lt _ _ _ (hcn_lt w hw' c u hu)]; exact hiu
    · have : w = hq.length := by omega
      subst this
      rw [colorsAt_append_self]
      intro i hi
      refine Finset.mem_biUnion.2 ⟨f i c, ?_, (hg.2.1 i hi c hc).2.2⟩
      simp only [newSt, if_true, if_pos hc]
      exact Finset.mem_image_of_mem _ hi
  · exact (ss_ext_single hq s col hs hlegal).legal hI.legq

def ssPQ (P : Par) (N : ℕ) (h : History) : Prop :=
  P.K ≤ colorCount h ∧ h.length ≤ N ∧ (historyGraph h).Colorable 3 ∧ ∀ v, postDegree h v ≤ P.D

def ssPT (P : Par) (N : ℕ) (h : History) : Prop :=
  h.length ≤ N * P.W ∧ (historyGraph h).Colorable 3 ∧ (∀ v, postDegree h v ≤ P.W + P.B) ∧
    P.K ≤ colorCount h

theorem ss_allColors_sub (P : Par) (hP : ParOK P) (hq ht : History) (st : SimSt)
    (hI : Inv P hq ht st) : allColors hq ⊆ allColors ht := by
  intro i hi
  unfold allColors at hi
  obtain ⟨w, hw, hiw⟩ := Finset.mem_biUnion.1 hi
  obtain ⟨u, -, hiu⟩ := Finset.mem_biUnion.1 (hI.col w (Finset.mem_range.1 hw) 0 hP.D_pos hiw)
  exact colorsAt_subset_allColors ht u hiu

theorem ss_gen (P : Par) (hP : ParOK P) (N : ℕ) (S : Construction) :
    ∀ (hq ht : History) (st : SimSt), Inv P hq ht st → AllOutcomes P.q S hq (ssPQ P N) →
      AllOutcomes P.t (sim P S hq st ht) ht (ssPT P N) := by
  induction S with
  | stop =>
    intro hq ht st hI hS
    obtain ⟨hK, hN, hcol, -⟩ := hS
    refine ⟨?_, invG_colorable P hP hq ht st hI.g hcol, invG_postDegree P hP hq ht st hI.g, ?_⟩
    · rw [hI.g.len]; exact Nat.mul_le_mul_right _ hN
    · exact hK.trans (Finset.card_le_card (ss_allColors_sub P hP hq ht st hI))
  | present s next ih =>
    intro hq ht st hI hS
    obtain ⟨hs, hnext⟩ := hS
    obtain ⟨hf, hfext, hfK, hfN, hfcol, hfdeg⟩ := AllOutcomes_exists (hnext _ (fresh_legal P.q hq s))
    obtain ⟨ef, hef⟩ := ss_ext_eq hfext
    have hcolD := ss_colIdx_lt P hq s (fresh P.q hq) hf hI.g.qnbr hs ⟨ef, hef⟩ hfdeg
    have hEsub := ss_extSet_sub P hP hq ht st s hI.g hs
    rw [sim]
    rw [Prog.AO_toC]
    unfold block
    show ((copies P.j (extSet hq st s) P.R).bind _).AO P.t ht _
    rw [Prog.AO_bind]
    refine Prog.AO_mono (ss_copies_spec P.t P.j _ P.R ht hEsub) (fun L h1 hext hc => ?_)
    dsimp only [Prog.AO]
    split_ifs with hsel
    · obtain ⟨hleg, hI'⟩ := ss_newInv P hP hq ht st s hI hs hcolD L h1 hext hc hsel.choose
        hsel.choose_spec.choose hsel.choose_spec.choose_spec
      exact ih _ _ _ _ hI' (hnext _ hleg)
    · show ssPT P N h1
      have hG := ss_newInvG P hP hq ht st s (fresh P.q hq) hI.g hs L h1 hext hc none
        (fun _ _ h => by cases h)
      have hcol' : (historyGraph (hq ++ [(s, fresh P.q hq)])).Colorable 3 :=
        prefix_colorable _ ef 3 (hef ▸ hfcol)
      refine ⟨?_, invG_colorable P hP _ h1 _ hG hcol', invG_postDegree P hP _ h1 _ hG, ?_⟩
      · rw [hG.len]
        apply Nat.mul_le_mul_right
        have : (hq ++ [(s, fresh P.q hq)]).length ≤ hf.length := by rw [hef]; simp
        omega
      · by_contra hK
        exact hsel (ss_exists_goodSel P hP hq ht _ L h1 hI.g.len hc (by omega))

theorem sim_AO (P : Par) (hP : ParOK P) (N : ℕ) (S : Construction)
    (hS : AllOutcomes P.q S [] (fun h => P.K ≤ colorCount h ∧ h.length ≤ N ∧
      (historyGraph h).Colorable 3 ∧ ∀ v, postDegree h v ≤ P.D)) :
    AllOutcomes P.t (sim P S [] initSt []) [] (fun h => h.length ≤ N * P.W ∧
      (historyGraph h).Colorable 3 ∧ (∀ v, postDegree h v ≤ P.W + P.B) ∧
      P.K ≤ colorCount h) := by
  refine ss_gen P hP N S [] [] initSt ⟨⟨by simp, fun v hv => by simp at hv,
    fun y hy => by simp at hy, fun w c u hu => by simp [initSt] at hu,
    fun w c c' u u' hu => by simp [initSt] at hu⟩,
    fun w hw => by simp at hw, legal_nil _, legal_nil _⟩ hS

end OTCX
end OnlineThreeColorBounds.LowerBound

set_option autoImplicit false

namespace OnlineThreeColorBounds.LowerBound
namespace OTCX

theorem fs_nat_bounds (t q : ℕ) (ht : 1 ≤ t) (htq : t < q) :
    q ≤ t + (q - t + (t + 1) / 2 - 1) / ((t + 1) / 2) * ((t + 1) / 2) ∧
    ((q - t + (t + 1) / 2 - 1) / ((t + 1) / 2) + 1) * t ≤ 2 * q := by
  set s := (t + 1) / 2 with hs
  have hs1 : 1 ≤ s := by omega
  have hs2 : t ≤ 2 * s := by omega
  have hs3 : 2 * s ≤ t + 1 := by omega
  set j := (q - t + s - 1) / s with hj
  have h1 : q - t + s - 1 < j * s + s := by
    have := Nat.lt_div_mul_add (a := q - t + s - 1) (show 0 < s by omega)
    rw [hj]; linarith
  have h2 : j * s ≤ q - t + s - 1 := Nat.div_mul_le_self _ _
  refine ⟨by omega, ?_⟩
  have h3 : j * t ≤ j * (2 * s) := Nat.mul_le_mul_left _ hs2
  have h4 : j * (2 * s) = 2 * (j * s) := by ring
  have h5 : (j + 1) * t = j * t + t := by ring
  omega

theorem fs_pow_le (t q j : ℕ) (ht : 1 ≤ t) (hjt : (j + 1) * t ≤ 2 * q) :
    ((ampSize j : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * (q : ℝ) / (t : ℝ)) := by
  have h1 : ((ampSize j : ℕ) : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
    unfold ampSize
    have : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
    rw [Nat.cast_sub this]; push_cast; linarith
  refine h1.trans ?_
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have htr : (0 : ℝ) < t := by exact_mod_cast ht
  rw [le_div_iff₀ htr]
  exact_mod_cast hjt

theorem fold_simulation_proof :
    ∃ C : ℝ, 0 < C ∧ ∀ t q K N D : ℕ, 1 ≤ t → t < q → q ≤ K → 0 < D →
      ∀ S : Construction, BoundedConstruction q 3 N D S → Forces q 3 K S →
        ∃ (N' D' : ℕ) (S' : Construction),
          BoundedConstruction t 3 N' D' S' ∧ Forces t 3 K S' ∧
          (N' : ℝ) ≤ C * (K : ℝ) ^ 2 * (q : ℝ) * (N : ℝ) * (D : ℝ) *
            (2 : ℝ) ^ (C * (q : ℝ) / (t : ℝ)) ∧
          (D' : ℝ) ≤ C * (K : ℝ) ^ 2 * (q : ℝ) * (D : ℝ) *
            (2 : ℝ) ^ (C * (q : ℝ) / (t : ℝ)) := by
  refine ⟨2, by norm_num, ?_⟩
  intro t q K N D ht htq hqK hD S hB hF
  obtain ⟨hen, hjt⟩ := fs_nat_bounds t q ht htq
  set j := (q - t + (t + 1) / 2 - 1) / ((t + 1) / 2) with hj
  let P : Par := ⟨t, q, K, D, j⟩
  have hP : ParOK P := ⟨ht, show 1 ≤ q by omega, show 1 ≤ K by omega, hD, by simpa [P] using hen⟩
  have hS : AllOutcomes P.q S [] (fun h => P.K ≤ colorCount h ∧ h.length ≤ N ∧
      (historyGraph h).Colorable 3 ∧ ∀ v, postDegree h v ≤ P.D) :=
    AllOutcomes_mono (AO_of_forces hF hB) (fun _ _ hh => ⟨hh.2, hh.1⟩)
  have hsim := sim_AO P hP N S hS
  refine ⟨N * P.W, P.W + P.B, sim P S [] initSt [], ?_, ?_, ?_, ?_⟩
  · exact AllOutcomes_mono hsim (fun _ _ hh => ⟨hh.1, hh.2.1, hh.2.2.1⟩)
  · exact forces_of_AO (AllOutcomes_mono hsim (fun _ _ hh => ⟨hh.2.1, hh.2.2.2⟩))
  · have hB2 := fs_pow_le t q j ht hjt
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
    have hKK : (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
    have hpos : (0 : ℝ) ≤ (q : ℝ) * N * D := by positivity
    have hE : (2 : ℝ) * q / t = 2 * (q : ℝ) / (t : ℝ) := rfl
    show ((N * (K * q * D * ampSize j) : ℕ) : ℝ) ≤ _
    push_cast
    have h0 : (0 : ℝ) ≤ ((ampSize j : ℕ) : ℝ) := Nat.cast_nonneg _
    calc (N : ℝ) * (K * q * D * (ampSize j : ℝ))
        = (K : ℝ) * ((q : ℝ) * N * D) * (ampSize j : ℝ) := by ring
      _ ≤ (K : ℝ) ^ 2 * ((q : ℝ) * N * D) * (2 : ℝ) ^ (2 * (q : ℝ) / (t : ℝ)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hKK hpos) hB2 h0 (by positivity)
      _ ≤ 2 * (K : ℝ) ^ 2 * q * N * D * (2 : ℝ) ^ (2 * (q : ℝ) / (t : ℝ)) := by
          have : (0 : ℝ) ≤ (K : ℝ) ^ 2 * ((q : ℝ) * N * D) * (2 : ℝ) ^ (2 * (q : ℝ) / (t : ℝ)) := by
            positivity
          nlinarith
  · have hB2 := fs_pow_le t q j ht hjt
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
    have hKK : (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
    show ((K * q * D * ampSize j + ampSize j : ℕ) : ℝ) ≤ _
    push_cast
    have h0 : (0 : ℝ) ≤ ((ampSize j : ℕ) : ℝ) := Nat.cast_nonneg _
    have hKqD : (1 : ℝ) ≤ K * q * D := by
      have := mul_le_mul hK1 hq1 (by norm_num) (by positivity)
      have := mul_le_mul this hD1 (by norm_num) (by positivity)
      simpa using this
    calc (K : ℝ) * q * D * (ampSize j : ℝ) + (ampSize j : ℝ)
        = ((K : ℝ) * q * D + 1) * (ampSize j : ℝ) := by ring
      _ ≤ (2 * ((K : ℝ) ^ 2 * q * D)) * (2 : ℝ) ^ (2 * (q : ℝ) / (t : ℝ)) := by
          apply mul_le_mul _ hB2 h0 (by positivity)
          have : (K : ℝ) * q * D ≤ (K : ℝ) ^ 2 * q * D := by
            have hqD : (0 : ℝ) ≤ q * D := by positivity
            nlinarith
          linarith
      _ = 2 * (K : ℝ) ^ 2 * q * D * (2 : ℝ) ^ (2 * (q : ℝ) / (t : ℝ)) := by ring

end OTCX
end OnlineThreeColorBounds.LowerBound

open OnlineThreeColorBounds.LowerBound in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ t q K N D : ℕ, 1 ≤ t → t < q → q ≤ K → 0 < D →
      ∀ S : Construction, BoundedConstruction q 3 N D S → Forces q 3 K S →
        ∃ (N' D' : ℕ) (S' : Construction),
          BoundedConstruction t 3 N' D' S' ∧ Forces t 3 K S' ∧
          (N' : ℝ) ≤ C * (K : ℝ) ^ 2 * (q : ℝ) * (N : ℝ) * (D : ℝ) *
            (2 : ℝ) ^ (C * (q : ℝ) / (t : ℝ)) ∧
          (D' : ℝ) ≤ C * (K : ℝ) ^ 2 * (q : ℝ) * (D : ℝ) *
            (2 : ℝ) ^ (C * (q : ℝ) / (t : ℝ)) :=
  OnlineThreeColorBounds.LowerBound.OTCX.fold_simulation_proof
