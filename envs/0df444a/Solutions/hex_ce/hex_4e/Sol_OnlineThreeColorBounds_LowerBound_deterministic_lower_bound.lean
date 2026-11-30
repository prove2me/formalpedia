-- Prove2me | solution 1 for OnlineThreeColorBounds.LowerBound.deterministic_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:57:49.678117+00:00
-- url     : https://prove2.me/submissions/a00c921f-9c5e-4887-a41f-92dac260d506

import Definitions.hex_3a.hex_61.Def_OnlineThreeColorBounds_LowerBound_Construction
import Theorems.hex_d6.hex_9a.Thm_OnlineThreeColorBounds_LowerBound_fold_simulation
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

theorem asy_nat (A μ X b h : ℕ) (hμ : 3 * A + 3 ≤ 2 ^ μ) (hb1 : 1 ≤ b) (hh1 : 1 ≤ h)
    (hbX : 2 ^ μ * 2 ^ (3 * b) ≤ X) (hhX : 2 ^ μ * b * h ^ 3 ≤ X)
    (hhX' : X < 2 ^ μ * b * (h + 1) ^ 3) :
    (A + 3 * (b * h) + A * 2 ^ b) * (h * (h + 1) / 2) ≤ X := by
  have hMpos : 0 < 2 ^ μ := by positivity
  have h1 : (2 ^ b) ^ 3 < (b * (h + 1)) ^ 3 := by
    have hlt : 2 ^ μ * (2 ^ b) ^ 3 < 2 ^ μ * (b * (h + 1) ^ 3) := by
      calc 2 ^ μ * (2 ^ b) ^ 3 = 2 ^ μ * 2 ^ (3 * b) := by rw [← pow_mul, mul_comm b 3]
        _ ≤ X := hbX
        _ < 2 ^ μ * b * (h + 1) ^ 3 := hhX'
        _ = 2 ^ μ * (b * (h + 1) ^ 3) := by ring
    have h2 : (2 ^ b) ^ 3 < b * (h + 1) ^ 3 := lt_of_mul_lt_mul_left hlt (Nat.zero_le _)
    calc (2 ^ b) ^ 3 < b * (h + 1) ^ 3 := h2
      _ ≤ b ^ 3 * (h + 1) ^ 3 := Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) b)
      _ = (b * (h + 1)) ^ 3 := by ring
  have h2 : 2 ^ b < b * (h + 1) := lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) h1
  have hbh : b ≤ b * h := Nat.le_mul_of_pos_right b hh1
  have hbh1 : 1 ≤ b * h := le_trans hb1 hbh
  have e1 : b * (h + 1) = b * h + b := by ring
  have h3 : 2 ^ b ≤ 2 * (b * h) := by omega
  have hE : A + 3 * (b * h) + A * 2 ^ b ≤ 2 ^ μ * (b * h) := by
    have hA1 : A ≤ A * (b * h) := Nat.le_mul_of_pos_right A hbh1
    have hA2 : A * 2 ^ b ≤ A * (2 * (b * h)) := Nat.mul_le_mul_left A h3
    calc A + 3 * (b * h) + A * 2 ^ b ≤ A * (b * h) + 3 * (b * h) + A * (2 * (b * h)) := by omega
      _ = (3 * A + 3) * (b * h) := by ring
      _ ≤ 2 ^ μ * (b * h) := Nat.mul_le_mul_right _ hμ
  have hk : h * (h + 1) / 2 ≤ h * h := by
    apply Nat.div_le_of_le_mul
    have : h ≤ h * h := Nat.le_mul_of_pos_right h hh1
    have e2 : h * (h + 1) = h * h + h := by ring
    omega
  calc (A + 3 * (b * h) + A * 2 ^ b) * (h * (h + 1) / 2) ≤ (2 ^ μ * (b * h)) * (h * h) :=
        Nat.mul_le_mul hE hk
    _ = 2 ^ μ * b * h ^ 3 := by ring
    _ ≤ X := hhX

theorem asy_F (C₁ : ℝ) (b h : ℕ) :
    C₁ * ((2 : ℝ) ^ (b * h)) ^ 3 * (2 : ℝ) ^ (C₁ * (2 : ℝ) ^ b) ≤
      (2 : ℝ) ^ (⌈C₁⌉₊ + 3 * (b * h) + ⌈C₁⌉₊ * 2 ^ b) := by
  have hA : C₁ ≤ (⌈C₁⌉₊ : ℝ) := Nat.le_ceil C₁
  have h1 : C₁ ≤ (2 : ℝ) ^ ⌈C₁⌉₊ :=
    hA.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := ⌈C₁⌉₊)).le)
  have h2 : (2 : ℝ) ^ (C₁ * (2 : ℝ) ^ b) ≤ (2 : ℝ) ^ (⌈C₁⌉₊ * 2 ^ b) := by
    rw [show (2 : ℝ) ^ (⌈C₁⌉₊ * 2 ^ b) = (2 : ℝ) ^ (((⌈C₁⌉₊ * 2 ^ b : ℕ) : ℝ)) from
      (Real.rpow_natCast _ _).symm]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    exact mul_le_mul_of_nonneg_right hA (by positivity)
  calc C₁ * ((2 : ℝ) ^ (b * h)) ^ 3 * (2 : ℝ) ^ (C₁ * (2 : ℝ) ^ b)
      ≤ (2 : ℝ) ^ ⌈C₁⌉₊ * ((2 : ℝ) ^ (b * h)) ^ 3 * (2 : ℝ) ^ (⌈C₁⌉₊ * 2 ^ b) := by
        apply mul_le_mul _ h2 (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (2 : ℝ) ^ (⌈C₁⌉₊ + 3 * (b * h) + ⌈C₁⌉₊ * 2 ^ b) := by
        rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring

theorem asy_real (M X Λ b h : ℕ) (hM : 1 ≤ M) (hX1 : 1 ≤ X) (hb : Λ + 1 ≤ 4 * b) (hh1 : 1 ≤ h)
    (hhX' : X < M * b * (h + 1) ^ 3) (y : ℝ) (hy1 : (X : ℝ) ≤ y) (hy2 : y < X + 1) (L : ℝ)
    (hL0 : 0 ≤ L) (hL : L ≤ Λ + 1) :
    (1 / (256 * (M : ℝ))) * y ^ (1 / 3 : ℝ) * L ^ (2 / 3 : ℝ) ≤ ((b * h : ℕ) : ℝ) := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hy0 : 0 ≤ y := le_trans (by positivity) hy1
  set c : ℝ := 1 / (256 * (M : ℝ)) with hc
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one (by positivity)]; linarith
  have hu : 0 ≤ c * y ^ (1 / 3 : ℝ) * L ^ (2 / 3 : ℝ) := by positivity
  rw [← pow_le_pow_iff_left₀ hu (by positivity) (by norm_num : (3 : ℕ) ≠ 0)]
  have e1 : (y ^ (1 / 3 : ℝ)) ^ 3 = y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy0]; norm_num
  have e2 : (L ^ (2 / 3 : ℝ)) ^ 3 = L ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0,
      show (2 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [mul_pow, mul_pow, e1, e2]
  have hX8 : X < 8 * (M * b * h ^ 3) := by
    have : (h + 1) ^ 3 ≤ (2 * h) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    calc X < M * b * (h + 1) ^ 3 := hhX'
      _ ≤ M * b * (2 * h) ^ 3 := Nat.mul_le_mul_left _ this
      _ = 8 * (M * b * h ^ 3) := by ring
  have hX8r : (X : ℝ) ≤ 8 * ((M : ℝ) * b * h ^ 3) := by exact_mod_cast hX8.le
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hy : y ≤ 16 * ((M : ℝ) * b * h ^ 3) := by linarith
  have hbr : (Λ : ℝ) + 1 ≤ 4 * b := by exact_mod_cast hb
  have hL2 : L ^ 2 ≤ (4 * (b : ℝ)) ^ 2 := pow_le_pow_left₀ hL0 (by linarith) 2
  have hc3 : c ^ 3 ≤ c := pow_le_of_le_one hc0 hc1 (by norm_num)
  calc c ^ 3 * y * L ^ 2 ≤ c * (16 * ((M : ℝ) * b * h ^ 3)) * (4 * (b : ℝ)) ^ 2 := by
        apply mul_le_mul _ hL2 (by positivity) (by positivity)
        exact mul_le_mul hc3 hy hy0 hc0
    _ = (((b * h : ℕ) : ℝ)) ^ 3 := by
        rw [hc]; push_cast; field_simp; ring

theorem asym (C₁ : ℝ) (hC : 1 ≤ C₁) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 4 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      ∃ b h : ℕ, 1 ≤ b ∧ 1 ≤ h ∧
        (C₁ * ((2 : ℝ) ^ (b * h)) ^ 3 * (2 : ℝ) ^ (C₁ * (2 : ℝ) ^ b)) ^ (h * (h + 1) / 2) ≤ (n : ℝ) ∧
        (2 : ℝ) ^ (c * (Real.logb 2 (n : ℝ)) ^ (1 / 3 : ℝ) *
          (Real.logb 2 (Real.logb 2 (n : ℝ))) ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ (b * h) := by
  set A : ℕ := ⌈C₁⌉₊ with hAdef
  set μ : ℕ := 3 * A + 3 with hμdef
  have hμ : 3 * A + 3 ≤ 2 ^ μ := (Nat.lt_two_pow_self (n := μ)).le
  set M : ℕ := 2 ^ μ with hMdef
  have hM1 : 1 ≤ M := Nat.one_le_two_pow
  refine ⟨1 / (256 * (M : ℝ)), by positivity, 2 ^ (2 ^ (4 * μ + 11)), ?_, ?_⟩
  · have : 2 ≤ 2 ^ (4 * μ + 11) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (4 * μ + 11) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (2 ^ (4 * μ + 11)) := Nat.pow_le_pow_right (by norm_num) this
  intro n hn
  set X := Nat.log 2 n with hXdef
  set Λ := Nat.log 2 X with hΛdef
  have hX : 2 ^ (4 * μ + 11) ≤ X := Nat.le_log_of_pow_le (by norm_num) hn
  have hΛ : 4 * μ + 11 ≤ Λ := Nat.le_log_of_pow_le (by norm_num) hX
  have hX1 : 1 ≤ X := le_trans Nat.one_le_two_pow hX
  have hn0 : n ≠ 0 := by
    intro h0; rw [h0] at hn
    have := Nat.one_le_two_pow (n := 2 ^ (4 * μ + 11)); omega
  have hΛX : 2 ^ Λ ≤ X := Nat.pow_log_le_self 2 (by omega)
  have hXΛ : X < 2 ^ (Λ + 1) := Nat.lt_pow_succ_log_self (by norm_num) X
  set b := (Λ - μ) / 3 with hbdef
  have hb1 : 1 ≤ b := by omega
  have hb4 : Λ + 1 ≤ 4 * b := by omega
  have hbX : M * 2 ^ (3 * b) ≤ X := by
    calc M * 2 ^ (3 * b) ≤ 2 ^ μ * 2 ^ (Λ - μ) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ = 2 ^ Λ := by rw [← pow_add]; congr 1; omega
      _ ≤ X := hΛX
  set h := Nat.findGreatest (fun h => M * b * h ^ 3 ≤ X) X with hhdef
  have hhX : M * b * h ^ 3 ≤ X := Nat.findGreatest_spec (m := 0) (P := fun h => M * b * h ^ 3 ≤ X) (Nat.zero_le _)
    (show M * b * 0 ^ 3 ≤ X by rw [zero_pow (by norm_num), mul_zero]; exact Nat.zero_le _)
  have hh1 : 1 ≤ h := by
    apply Nat.le_findGreatest hX1
    have : b ≤ 2 ^ (3 * b) :=
      le_trans (Nat.lt_two_pow_self (n := b)).le (Nat.pow_le_pow_right (by norm_num) (by omega))
    calc M * b * 1 ^ 3 = M * b := by ring
      _ ≤ M * 2 ^ (3 * b) := Nat.mul_le_mul_left _ this
      _ ≤ X := hbX
  have hhX' : X < M * b * (h + 1) ^ 3 := by
    by_contra hcon
    push Not at hcon
    have hle : h + 1 ≤ X := by
      have e1 : h + 1 ≤ (h + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
      have e2 : (h + 1) ^ 3 ≤ M * b * (h + 1) ^ 3 :=
        Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
      omega
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self h) hle hcon
  refine ⟨b, h, hb1, hh1, ?_, ?_⟩
  ·
    have hnat := asy_nat A μ X b h hμ hb1 hh1 hbX hhX hhX'
    have hF := asy_F C₁ b h
    have hF0 : 0 ≤ C₁ * ((2 : ℝ) ^ (b * h)) ^ 3 * (2 : ℝ) ^ (C₁ * (2 : ℝ) ^ b) := by
      have : 0 ≤ C₁ := by linarith
      positivity
    calc (C₁ * ((2 : ℝ) ^ (b * h)) ^ 3 * (2 : ℝ) ^ (C₁ * (2 : ℝ) ^ b)) ^ (h * (h + 1) / 2)
        ≤ ((2 : ℝ) ^ (A + 3 * (b * h) + A * 2 ^ b)) ^ (h * (h + 1) / 2) :=
          pow_le_pow_left₀ hF0 hF _
      _ = (2 : ℝ) ^ ((A + 3 * (b * h) + A * 2 ^ b) * (h * (h + 1) / 2)) := by rw [← pow_mul]
      _ ≤ (2 : ℝ) ^ X := pow_le_pow_right₀ (by norm_num) hnat
      _ ≤ (n : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hn0
  ·
    have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
    set y := Real.logb 2 (n : ℝ) with hydef
    have hy1 : (X : ℝ) ≤ y := by
      rw [hydef, Real.le_logb_iff_rpow_le (by norm_num) hnpos, Real.rpow_natCast]
      exact_mod_cast Nat.pow_log_le_self 2 hn0
    have hy2 : y < X + 1 := by
      rw [hydef, Real.logb_lt_iff_lt_rpow (by norm_num) hnpos,
        show ((X : ℝ) + 1) = ((X + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) n
    have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX1
    have hypos : 0 < y := by linarith
    have hL0 : 0 ≤ Real.logb 2 y := Real.logb_nonneg (by norm_num) (by linarith)
    have hL : Real.logb 2 y ≤ Λ + 1 := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) hypos,
        show ((Λ : ℝ) + 1) = ((Λ + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      have : ((X : ℝ) + 1) ≤ ((2 ^ (Λ + 1) : ℕ) : ℝ) := by exact_mod_cast hXΛ
      push_cast at this
      linarith
    have key := asy_real M X Λ b h hM1 hX1 hb4 hh1 hhX' y hy1 hy2 (Real.logb 2 y) hL0 hL
    calc (2 : ℝ) ^ (1 / (256 * (M : ℝ)) * y ^ (1 / 3 : ℝ) * (Real.logb 2 y) ^ (2 / 3 : ℝ))
        ≤ (2 : ℝ) ^ (((b * h : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) key
      _ = (2 : ℝ) ^ (b * h) := Real.rpow_natCast _ _

end OTCX
end OnlineThreeColorBounds.LowerBound

set_option autoImplicit false

namespace OnlineThreeColorBounds.LowerBound
namespace OTCX

def FoldSimStmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ t q K N D : ℕ, 1 ≤ t → t < q → q ≤ K → 0 < D →
    ∀ S : Construction, BoundedConstruction q 3 N D S → Forces q 3 K S →
      ∃ (N' D' : ℕ) (S' : Construction),
        BoundedConstruction t 3 N' D' S' ∧ Forces t 3 K S' ∧
        (N' : ℝ) ≤ C * (K : ℝ) ^ 2 * (q : ℝ) * (N : ℝ) * (D : ℝ) *
          (2 : ℝ) ^ (C * (q : ℝ) / (t : ℝ)) ∧
        (D' : ℝ) ≤ C * (K : ℝ) ^ 2 * (q : ℝ) * (D : ℝ) *
          (2 : ℝ) ^ (C * (q : ℝ) / (t : ℝ))

def oneVertex : Construction := .present ∅ (fun _ => .stop)

theorem mn_oneVertex_graph (x : Finset ℕ) (k : ℕ) (hk : 1 ≤ k) :
    (historyGraph ([] ++ [((∅ : Finset ℕ), x)])).Colorable k := by
  refine ⟨SimpleGraph.Coloring.mk (fun _ => ⟨0, by omega⟩) ?_⟩
  intro u v huv
  exfalso
  have hu := u.isLt; have hv := v.isLt
  have h1 : ([] ++ [((∅ : Finset ℕ), x)]).length = 1 := by simp
  exact huv.1 (Fin.ext (by omega))

theorem mn_oneVertex_bounded (K : ℕ) : BoundedConstruction K 3 1 1 oneVertex := by
  classical
  unfold BoundedConstruction oneVertex
  refine ⟨by simp, fun x _ => ?_⟩
  refine ⟨by simp, mn_oneVertex_graph x 3 (by norm_num), fun v => ?_⟩
  unfold postDegree
  have : (Finset.univ.filter (fun w : Fin ([] ++ [((∅ : Finset ℕ), x)]).length =>
      v.val < w.val ∧ (historyGraph ([] ++ [((∅ : Finset ℕ), x)])).Adj v w)) = ∅ := by
    apply Finset.filter_false_of_mem
    intro w _ hw
    have := w.isLt; have := v.isLt
    have h1 : ([] ++ [((∅ : Finset ℕ), x)]).length = 1 := by simp
    omega
  rw [this]; simp

theorem mn_oneVertex_forces (K : ℕ) : Forces K 3 K oneVertex := by
  apply forces_of_AO
  unfold oneVertex
  refine ⟨by simp, fun x hx => ?_⟩
  refine ⟨mn_oneVertex_graph x 3 (by norm_num), ?_⟩
  unfold colorCount allColors
  have : (Finset.range ([] ++ [((∅ : Finset ℕ), x)]).length).biUnion
      (colorsAt ([] ++ [((∅ : Finset ℕ), x)])) = x := by
    simp [colorsAt]
  rw [this, hx.1]

theorem mn_bounded_mono {t k N D D' : ℕ} {S : Construction} (h : BoundedConstruction t k N D S)
    (hD : D ≤ D') : BoundedConstruction t k N D' S :=
  AllOutcomes_mono h (fun _ _ hh => ⟨hh.1, hh.2.1, fun v => (hh.2.2 v).trans hD⟩)

theorem mn_step_le (C C₁ : ℝ) (hC : 0 < C) (hC1 : C ≤ C₁) (b h i : ℕ) (hi : i + 1 ≤ h) (X : ℝ)
    (hX : 0 ≤ X) :
    C * ((2 ^ (b * h) : ℕ) : ℝ) ^ 2 * ((2 ^ (b * (i + 1)) : ℕ) : ℝ) * X *
      (2 : ℝ) ^ (C * ((2 ^ (b * (i + 1)) : ℕ) : ℝ) / ((2 ^ (b * i) : ℕ) : ℝ)) ≤
    (C₁ * ((2 : ℝ) ^ (b * h)) ^ 3 * (2 : ℝ) ^ (C₁ * (2 : ℝ) ^ b)) * X := by
  push_cast
  have hq : (2 : ℝ) ^ (b * (i + 1)) / (2 : ℝ) ^ (b * i) = (2 : ℝ) ^ b := by
    rw [div_eq_iff (by positivity), ← pow_add]; congr 1; ring
  have hq' : C * (2 : ℝ) ^ (b * (i + 1)) / (2 : ℝ) ^ (b * i) = C * (2 : ℝ) ^ b := by
    rw [mul_div_assoc, hq]
  rw [hq']
  have hK : (2 : ℝ) ^ (b * (i + 1)) ≤ (2 : ℝ) ^ (b * h) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hi)
  have hE : (2 : ℝ) ^ (C * (2 : ℝ) ^ b) ≤ (2 : ℝ) ^ (C₁ * (2 : ℝ) ^ b) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right hC1 (by positivity))
  have hKpos : (0 : ℝ) ≤ (2 : ℝ) ^ (b * h) := by positivity
  have h1 : C * ((2 : ℝ) ^ (b * h)) ^ 2 * (2 : ℝ) ^ (b * (i + 1)) ≤
      C₁ * ((2 : ℝ) ^ (b * h)) ^ 3 := by
    have : ((2 : ℝ) ^ (b * h)) ^ 2 * (2 : ℝ) ^ (b * (i + 1)) ≤ ((2 : ℝ) ^ (b * h)) ^ 3 := by
      have := mul_le_mul_of_nonneg_left hK (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ (b * h)) ^ 2)
      simpa [pow_succ] using this
    calc C * ((2 : ℝ) ^ (b * h)) ^ 2 * (2 : ℝ) ^ (b * (i + 1))
        = C * (((2 : ℝ) ^ (b * h)) ^ 2 * (2 : ℝ) ^ (b * (i + 1))) := by ring
      _ ≤ C₁ * ((2 : ℝ) ^ (b * h)) ^ 3 :=
          mul_le_mul hC1 this (by positivity) (by linarith)
  calc C * ((2 : ℝ) ^ (b * h)) ^ 2 * (2 : ℝ) ^ (b * (i + 1)) * X * (2 : ℝ) ^ (C * (2 : ℝ) ^ b)
      = (C * ((2 : ℝ) ^ (b * h)) ^ 2 * (2 : ℝ) ^ (b * (i + 1))) * (2 : ℝ) ^ (C * (2 : ℝ) ^ b) * X := by
        ring
    _ ≤ (C₁ * ((2 : ℝ) ^ (b * h)) ^ 3) * (2 : ℝ) ^ (C₁ * (2 : ℝ) ^ b) * X := by
        apply mul_le_mul_of_nonneg_right _ hX
        exact mul_le_mul h1 hE (by positivity)
          (mul_nonneg (lt_of_lt_of_le hC hC1).le (by positivity))

theorem mn_F_ge_one (C₁ : ℝ) (hC1 : 1 ≤ C₁) (b h : ℕ) :
    1 ≤ C₁ * ((2 : ℝ) ^ (b * h)) ^ 3 * (2 : ℝ) ^ (C₁ * (2 : ℝ) ^ b) := by
  have h1 : 1 ≤ ((2 : ℝ) ^ (b * h)) ^ 3 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have h2 : 1 ≤ (2 : ℝ) ^ (C₁ * (2 : ℝ) ^ b) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have := mul_le_mul hC1 h1 (by norm_num) (by linarith)
  have := mul_le_mul this h2 (by norm_num) (by positivity)
  simpa using this

theorem mn_chain (hfs : FoldSimStmt) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ b h : ℕ, 1 ≤ b → ∀ s, s ≤ h →
      ∃ (N D : ℕ) (S : Construction), 0 < D ∧
        BoundedConstruction (2 ^ (b * (h - s))) 3 N D S ∧
        Forces (2 ^ (b * (h - s))) 3 (2 ^ (b * h)) S ∧
        (D : ℝ) ≤ (C₁ * ((2 : ℝ) ^ (b * h)) ^ 3 * (2 : ℝ) ^ (C₁ * (2 : ℝ) ^ b)) ^ s ∧
        (N : ℝ) ≤ (C₁ * ((2 : ℝ) ^ (b * h)) ^ 3 * (2 : ℝ) ^ (C₁ * (2 : ℝ) ^ b)) ^ (s * (s + 1) / 2) := by
  obtain ⟨C, hC, hfold⟩ := hfs
  refine ⟨max C 1, le_max_right _ _, fun b h hb s => ?_⟩
  set F := max C 1 * ((2 : ℝ) ^ (b * h)) ^ 3 * (2 : ℝ) ^ (max C 1 * (2 : ℝ) ^ b) with hF
  have hF1 : 1 ≤ F := mn_F_ge_one _ (le_max_right _ _) b h
  induction s with
  | zero =>
    intro _
    refine ⟨1, 1, oneVertex, by norm_num, ?_, ?_, by simp, by simp⟩
    · simpa using mn_oneVertex_bounded (2 ^ (b * h))
    · simpa using mn_oneVertex_forces (2 ^ (b * h))
  | succ s ih =>
    intro hs
    obtain ⟨N, D, S, hD, hB, hFo, hDle, hNle⟩ := ih (by omega)
    set i := h - (s + 1) with hi
    have hhs : h - s = i + 1 := by omega
    rw [hhs] at hB hFo
    have ht1 : 1 ≤ 2 ^ (b * i) := Nat.one_le_two_pow
    have htq : 2 ^ (b * i) < 2 ^ (b * (i + 1)) :=
      Nat.pow_lt_pow_right (by norm_num) (by nlinarith)
    have hqK : 2 ^ (b * (i + 1)) ≤ 2 ^ (b * h) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (by omega))
    obtain ⟨N', D', S', hB', hF', hN', hD'⟩ := hfold _ _ _ N D ht1 htq hqK hD S hB hFo
    have hstep := fun X hX => mn_step_le C (max C 1) hC (le_max_left _ _) b h i (by omega) X hX
    refine ⟨N', max D' 1, S', by omega, mn_bounded_mono hB' (le_max_left _ _), hF', ?_, ?_⟩
    · have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
      have h1 : (D' : ℝ) ≤ F * D := by
        refine hD'.trans ?_
        have := hstep D hD0
        rw [← hF] at this; exact this
      have h2 : F * D ≤ F ^ (s + 1) := by
        rw [pow_succ']; exact mul_le_mul_of_nonneg_left hDle (by linarith)
      have h3 : (1 : ℝ) ≤ F * D := by
        have : (1 : ℝ) ≤ D := by exact_mod_cast hD
        nlinarith
      push_cast
      exact max_le (h1.trans h2) (h3.trans h2)
    · have hND : (0 : ℝ) ≤ N * D := by positivity
      have h1 : (N' : ℝ) ≤ F * (N * D) := by
        refine hN'.trans ?_
        have := hstep (N * D) hND
        rw [← hF] at this
        exact (by ring : _ = _).trans_le this
      have hexp : (s + 1) * (s + 1 + 1) / 2 = s * (s + 1) / 2 + s + 1 := by
        have : (s + 1) * (s + 1 + 1) = s * (s + 1) + 2 * (s + 1) := by ring
        rw [this, Nat.add_mul_div_left _ _ (by norm_num)]; ring
      rw [hexp, pow_add, pow_add, pow_one]
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
      refine h1.trans ?_
      have : (N : ℝ) * D ≤ F ^ (s * (s + 1) / 2) * F ^ s :=
        mul_le_mul hNle hDle hD0 (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ F)]

theorem main_of_fold (hfs : FoldSimStmt) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 4 ≤ n₀ ∧
      ∀ n : ℕ, n₀ ≤ n → ∀ A : OnlineAlgorithm, ProperAt 1 3 n (A n) →
        ∃ G : SimpleGraph (Fin n), G.Colorable 3 ∧
          (2 : ℝ) ^ (c * (Real.logb 2 (n : ℝ)) ^ (1 / 3 : ℝ) *
            (Real.logb 2 (Real.logb 2 (n : ℝ))) ^ (2 / 3 : ℝ)) ≤
              (colorCount (run (A n) G) : ℝ) := by
  obtain ⟨C₁, hC1, hchain⟩ := mn_chain hfs
  obtain ⟨c, hc, n₀, hn₀, hasym⟩ := asym C₁ hC1
  refine ⟨c, hc, n₀, hn₀, fun n hn A hA => ?_⟩
  obtain ⟨b, h, hb, hh, hFn, hK⟩ := hasym n hn
  obtain ⟨N, D, S, _, hB, hFo, _, hNle⟩ := hchain b h hb h le_rfl
  simp only [Nat.sub_self, Nat.mul_zero, pow_zero] at hB hFo
  have hNn : N ≤ n := by exact_mod_cast hNle.trans hFn
  have hAO : AllOutcomes 1 S [] (fun h' => (historyGraph h').Colorable 3 ∧ h'.length ≤ n ∧
      2 ^ (b * h) ≤ colorCount h') :=
    AllOutcomes_mono (AO_of_forces hFo hB)
      (fun _ _ hh => ⟨hh.1.2.1, hh.1.1.trans hNn, hh.2⟩)
  obtain ⟨hKc, hcol, hlen, hcons⟩ := play_of_AO hAO hA
  set h₀ := play (A n) S [] with hh₀
  refine ⟨padG (historyGraph h₀) n, padG_colorable _ (by norm_num) hcol, ?_⟩
  obtain ⟨e, he⟩ := run_padG (A n) (historyGraph h₀) n hlen
  rw [he, run_historyGraph _ _ hcons]
  refine hK.trans ?_
  have : 2 ^ (b * h) ≤ colorCount (h₀ ++ e) := hKc.trans (colorCount_append_mono _ _)
  exact_mod_cast this

end OTCX
end OnlineThreeColorBounds.LowerBound

open OnlineThreeColorBounds.LowerBound in
theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 4 ≤ n₀ ∧
      ∀ n : ℕ, n₀ ≤ n → ∀ A : OnlineAlgorithm, ProperAt 1 3 n (A n) →
        ∃ G : SimpleGraph (Fin n), G.Colorable 3 ∧
          (2 : ℝ) ^ (c * (Real.logb 2 (n : ℝ)) ^ (1 / 3 : ℝ) *
            (Real.logb 2 (Real.logb 2 (n : ℝ))) ^ (2 / 3 : ℝ)) ≤
              (colorCount (run (A n) G) : ℝ) :=
  OnlineThreeColorBounds.LowerBound.OTCX.main_of_fold fold_simulation
