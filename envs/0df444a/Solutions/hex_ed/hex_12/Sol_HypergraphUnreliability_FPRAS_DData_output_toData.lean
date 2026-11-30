-- Prove2me | solution 1 for HypergraphUnreliability.FPRAS.DData.output_toData
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:45:48.345893+00:00
-- url     : https://prove2.me/submissions/9763d556-6648-4d7d-a660-5b3e997c6327

import Mathlib
import Definitions.hex_a2.hex_f7.Def_HypergraphUnreliability_FPRAS_DiscreteData
import Definitions.hex_91.hex_d9.Def_HypergraphUnreliability_FPRAS_DiscreteSampler

open scoped BigOperators Classical

namespace HypergraphUnreliability.FPRAS.DData.Equiv

open HypergraphUnreliability.FPRAS Parse LabeledHypergraph

variable (x : RawInstance)

lemma n_eq : n (toData x) = x.n := rfl
lemma m_eq : m (toData x) = Discrete.m x := by simp [m, Discrete.m, toData]

lemma sum_fin_list {α M : Type} [AddCommMonoid M] (l : List α) (f : α → M) :
    ∑ i : Fin l.length, f (l.get i) = (l.map f).sum := Fin.sum_univ_fun_getElem l f

lemma β_eq : β (toData x) = Discrete.β x := by
  unfold β Discrete.β Discrete.denOf
  have h := sum_fin_list x.edges (fun ed : RawEdge x.n => ed.fail.den.size + 2)
  simp only [List.get_eq_getElem] at h
  simp only [List.get_eq_getElem]
  rw [h]; simp [toData, Function.comp_def]

lemma L_eq : L (toData x) = Discrete.L x := by
  simp [L, Discrete.L, β_eq, n_eq]
lemma cε_eq : cε (toData x) = Discrete.cε x := rfl
lemma Q_eq : Q (toData x) = Discrete.Q x := by
  simp [Q, Discrete.Q, L_eq, m_eq, cε_eq]

end HypergraphUnreliability.FPRAS.DData.Equiv

namespace HypergraphUnreliability.FPRAS.DData.Equiv

open HypergraphUnreliability.FPRAS Parse LabeledHypergraph

lemma finRange_map_val (k : ℕ) : (List.finRange k).map Fin.val = List.range k := by
  apply List.ext_getElem <;> simp

lemma list_sum_range {M : Type} [AddCommMonoid M] (k : ℕ) (f : ℕ → M) :
    ((List.range k).map f).sum = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.range_succ, Finset.sum_range_succ, ih]

lemma list_sum_flatMap {α M : Type} [AddCommMonoid M] (l : List α) (f : α → List M) :
    (l.flatMap f).sum = (l.map (fun a => (f a).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

lemma foldl_max_spec (l : List ℕ) (a : ℕ) :
    (∀ y ∈ a :: l, y ≤ l.foldl max a) ∧ l.foldl max a ∈ a :: l := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    obtain ⟨h1, h2⟩ := ih (max a b)
    simp only [List.foldl_cons]
    refine ⟨fun y hy => ?_, ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact (le_max_left _ _).trans (h1 _ (List.mem_cons_self))
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact (le_max_right _ _).trans (h1 _ (List.mem_cons_self))
        · exact h1 _ (List.mem_cons_of_mem _ hy)
    · rcases List.mem_cons.mp h2 with h | h
      · rw [h]; rcases max_choice a b with h' | h' <;> simp [h']
      · simp [h]

lemma foldl_min_spec (l : List ℕ) (a : ℕ) :
    (∀ y ∈ a :: l, l.foldl min a ≤ y) ∧ l.foldl min a ∈ a :: l := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    obtain ⟨h1, h2⟩ := ih (min a b)
    simp only [List.foldl_cons]
    refine ⟨fun y hy => ?_, ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact (h1 _ (List.mem_cons_self)).trans (min_le_left _ _)
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact (h1 _ (List.mem_cons_self)).trans (min_le_right _ _)
        · exact h1 _ (List.mem_cons_of_mem _ hy)
    · rcases List.mem_cons.mp h2 with h | h
      · rw [h]; rcases min_choice a b with h' | h' <;> simp [h']
      · simp [h]

/-- A nonempty list's `head`: its maximum or minimum. -/
lemma head_spec (ep : List ℕ) (hne : ep ≠ []) (c : Bool) :
    head ep c ∈ ep ∧ ∀ y ∈ ep, (if c then y ≤ head ep c else head ep c ≤ y) := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  cases c
  · obtain ⟨h1, h2⟩ := foldl_min_spec l a
    simp only [head, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.foldl_cons, min_self]
    exact ⟨h2, h1⟩
  · obtain ⟨h1, h2⟩ := foldl_max_spec l a
    simp only [head, ↓reduceIte, List.headD_cons, List.foldl_cons, max_self]
    exact ⟨h2, h1⟩

variable {k : ℕ}

/-- The list of representatives of a marked state. -/
def toL (s : MarkedState k) : List ℕ := (List.finRange k).map (fun v => (s.1 v).val)

lemma toL_length (s : MarkedState k) : (toL s).length = k := by simp [toL]

lemma toL_getD (s : MarkedState k) (v : Fin k) : (toL s).getD v.val 0 = (s.1 v).val := by
  simp [toL, List.getD_eq_getElem?_getD]

lemma mem_toL (s : MarkedState k) (a : Fin k) : a.val ∈ toL s ↔ a ∈ MarkedState.reps s := by
  simp [toL, MarkedState.reps, Fin.val_inj]

lemma toL_init : toL (MarkedState.init : MarkedState k) = List.range k := by
  simp [toL, MarkedState.init, finRange_map_val]

lemma K_eq (s : MarkedState k) : MarkedState.K s = (toL s).dedup.length := by
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup _)]
  have hd : (toL s).dedup.toFinset = (toL s).toFinset := by ext; simp [List.mem_dedup]
  rw [hd]
  unfold MarkedState.K MarkedState.reps toL
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  congr 1
  ext a; simp

variable {E : Type} (H : LabeledHypergraph k E)

/-- The data endpoints of an edge whose incidence list is `vs`. -/
lemma mem_endpoints (s : MarkedState k) (e : E) (vs : List (Fin k)) (hvs : H.inc e = vs.toFinset)
    (a : ℕ) : a ∈ endpoints (toL s) (vs.map Fin.val) ↔ ∃ b ∈ H.endpoints s e, b.val = a := by
  simp only [endpoints, List.mem_dedup, List.map_map, List.mem_map, Function.comp_apply,
    LabeledHypergraph.endpoints, hvs, Finset.mem_image, List.mem_toFinset]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨s.1 v, ⟨v, hv, rfl⟩, (toL_getD s v).symm⟩
  · rintro ⟨b, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v, hv, toL_getD s v⟩

lemma endpoints_length (s : MarkedState k) (e : E) (vs : List (Fin k)) (hvs : H.inc e = vs.toFinset) :
    (endpoints (toL s) (vs.map Fin.val)).length = (H.endpoints s e).card := by
  have hnd : (endpoints (toL s) (vs.map Fin.val)).Nodup := List.nodup_dedup _
  rw [← List.toFinset_card_of_nodup hnd]
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  congr 1
  ext a
  rw [List.mem_toFinset, mem_endpoints H s e vs hvs, Finset.mem_image]

lemma head_eq (s : MarkedState k) (e : E) (vs : List (Fin k)) (hvs : H.inc e = vs.toFinset)
    (hne : (H.endpoints s e).Nonempty) (c : Bool) :
    head (endpoints (toL s) (vs.map Fin.val)) c = (headOf (H.endpoints s e) hne c).val := by
  set ep := endpoints (toL s) (vs.map Fin.val)
  have hmem := mem_endpoints H s e vs hvs
  have hepne : ep ≠ [] := by
    obtain ⟨b, hb⟩ := hne
    intro h
    have := (hmem b.val).mpr ⟨b, hb, rfl⟩
    simp [ep, h] at this
  obtain ⟨hin, hext⟩ := head_spec ep hepne c
  obtain ⟨hb, hbE, hbv⟩ := (hmem _).mp hin
  have hh := headOf_mem (H.endpoints s e) hne c
  have hle := hext _ ((hmem _).mpr ⟨_, hh, rfl⟩)
  cases c
  · simp only [headOf, Bool.false_eq_true, ↓reduceIte] at hle ⊢
    have h2 : (H.endpoints s e).min' hne ≤ hb := Finset.min'_le _ _ hbE
    have h3 : (H.endpoints s e).min' hne ≤ hb := h2
    rw [← hbv] at hle ⊢
    exact le_antisymm hle (by exact_mod_cast h3)
  · simp only [headOf, ↓reduceIte] at hle ⊢
    have h2 : hb ≤ (H.endpoints s e).max' hne := Finset.le_max' _ _ hbE
    rw [← hbv] at hle ⊢
    exact le_antisymm (by exact_mod_cast h2) hle

lemma contract_eq (s : MarkedState k) (e : E) (vs : List (Fin k)) (hvs : H.inc e = vs.toFinset)
    (c : Bool) :
    toL (H.contract s e c) = contract (toL s) (endpoints (toL s) (vs.map Fin.val))
      (head (endpoints (toL s) (vs.map Fin.val)) c) := by
  have hmem0 := mem_endpoints H s e vs hvs
  have hhead := head_eq H s e vs hvs
  set ep := endpoints (toL s) (vs.map Fin.val)
  unfold contract
  simp only [toL]
  rw [List.map_map]
  apply List.map_congr_left
  intro v _
  simp only [Function.comp_apply, LabeledHypergraph.contract]
  have hmem := hmem0 (s.1 v).val
  by_cases hv : s.1 v ∈ H.endpoints s e
  · rw [dif_pos hv, if_pos (hmem.mpr ⟨_, hv, rfl⟩), hhead ⟨_, hv⟩ c]
  · rw [dif_neg hv, if_neg]
    intro h
    obtain ⟨b, hb, hbv⟩ := hmem.mp h
    exact hv (Fin.val_injective hbv ▸ hb)

end HypergraphUnreliability.FPRAS.DData.Equiv

namespace HypergraphUnreliability.FPRAS.DData.Equiv

open HypergraphUnreliability.FPRAS Parse LabeledHypergraph

variable (x : RawInstance)

lemma keep_eq (e : Fin x.edges.length) :
    Discrete.keep x e = keep (toData x) (x.edges.get e).fail.num (x.edges.get e).fail.den := by
  simp only [Discrete.keep, keep, L_eq, Q_eq, Discrete.numOf, Discrete.denOf]
  congr

lemma inc_eq (e : Fin x.edges.length) : x.hypergraph.inc e = (x.edges.get e).verts.toFinset := rfl

lemma step_eq (st : MarkedState x.n × ℚ) (a b : Fin x.n) (hab : a < b)
    (e : Fin x.edges.length) (c : Bool) (J : ℕ) :
    (toL (Discrete.stepState x ⟨{a, b}, Finset.card_pair (ne_of_lt hab)⟩ st e c J).1,
      (Discrete.stepState x ⟨{a, b}, Finset.card_pair (ne_of_lt hab)⟩ st e c J).2) =
    step (Q (toData x)) a.val b.val (toL st.1, st.2)
      ((x.edges.get e).verts.map Fin.val,
        keep (toData x) (x.edges.get e).fail.num (x.edges.get e).fail.den, c, J) := by
  have hc := contract_eq x.hypergraph st.1 e (x.edges.get e).verts (inc_eq x e) c
  have hl := endpoints_length x.hypergraph st.1 e (x.edges.get e).verts (inc_eq x e)
  have hkill : x.hypergraph.IsKilling ⟨{a, b}, Finset.card_pair (ne_of_lt hab)⟩ st.1 e c ↔
      (2 ≤ (endpoints (toL st.1) ((x.edges.get e).verts.map Fin.val)).length ∧
        ¬ (a.val ∈ toL (x.hypergraph.contract st.1 e c) ∧
          b.val ∈ toL (x.hypergraph.contract st.1 e c))) := by
    rw [hl, mem_toL, mem_toL]
    unfold IsKilling IsNonloop
    simp [Finset.insert_subset_iff]
  unfold Discrete.stepState step
  simp only
  rw [← hc]
  by_cases hk : x.hypergraph.IsKilling ⟨{a, b}, Finset.card_pair (ne_of_lt hab)⟩ st.1 e c
  · rw [if_pos hk, if_pos (hkill.mp hk)]
    simp [Discrete.y, keep_eq, Q_eq]
  · rw [if_neg hk, if_neg (fun h => hk (hkill.mpr h))]
    rw [keep_eq]
    split_ifs <;> rfl

end HypergraphUnreliability.FPRAS.DData.Equiv

namespace HypergraphUnreliability.FPRAS.DData.Equiv

open HypergraphUnreliability.FPRAS Parse LabeledHypergraph

lemma foldl_hom {α β γ : Type} (Φ : α → β) (f : α → γ → α) (g : β → γ → β)
    (h : ∀ acc y, Φ (f acc y) = g (Φ acc) y) (l : List γ) (a : α) :
    Φ (l.foldl f a) = l.foldl g (Φ a) := by
  induction l generalizing a with
  | nil => rfl
  | cons y l ih => simp only [List.foldl_cons]; rw [ih, h]

lemma foldl_range_fin {β : Type} (k : ℕ) (h : β → ℕ → β) (a : β) :
    (List.range k).foldl h a = (List.finRange k).foldl (fun acc e => h acc e.val) a := by
  rw [← finRange_map_val, List.foldl_map]

variable (x : RawInstance)

lemma edge_getD (e : Fin x.edges.length) :
    (toData x).2.1.getD e.val ([], (0, 0)) =
      ((x.edges.get e).verts.map Fin.val, ((x.edges.get e).fail.num, (x.edges.get e).fail.den)) := by
  simp [toData, List.getD_eq_getElem?_getD]

lemma runChain_eq (a b : Fin x.n) (hab : a < b) (ω : ℕ → Bool) (off : ℕ) :
    (toL (Discrete.runChain x ⟨{a, b}, Finset.card_pair (ne_of_lt hab)⟩ ω off).1,
      (Discrete.runChain x ⟨{a, b}, Finset.card_pair (ne_of_lt hab)⟩ ω off).2) =
    runChain (toData x) a.val b.val ω off := by
  set w : VertexPair x.n := ⟨{a, b}, Finset.card_pair (ne_of_lt hab)⟩
  let Φ : MarkedState x.n × ℚ → List ℕ × ℚ := fun st => (toL st.1, st.2)
  show Φ _ = _
  unfold Discrete.runChain runChain evList
  rw [List.foldl_flatMap]
  have hinit : Φ (MarkedState.init, 1) = (List.range (n (toData x)), 1) := by
    simp [Φ, toL_init, n_eq]
  rw [← hinit, L_eq]
  apply foldl_hom
  intro st s
  unfold Discrete.round
  rw [List.foldl_flatMap, show m (toData x) = x.edges.length from (by simp [m, toData]),
    foldl_range_fin]
  apply foldl_hom
  intro st e
  rw [List.foldl_map, edge_getD]
  apply foldl_hom
  intro st c
  simp only [Φ]
  rw [step_eq x st a b hab e c]
  simp [Discrete.draw, Discrete.m, Q_eq]

end HypergraphUnreliability.FPRAS.DData.Equiv

namespace HypergraphUnreliability.FPRAS.DData.Equiv

open HypergraphUnreliability.FPRAS Parse LabeledHypergraph

variable (x : RawInstance)

lemma chainBits_eq : chainBits (toData x) = Discrete.chainBits x := by
  simp [chainBits, Discrete.chainBits, events, Discrete.events, L_eq, m_eq, Q_eq]
lemma sampleBits_eq : sampleBits (toData x) = Discrete.sampleBits x := by
  simp [sampleBits, Discrete.sampleBits, chainBits_eq, n_eq]
lemma S_eq : S (toData x) = Discrete.S x := by
  simp [S, Discrete.S, N, Discrete.N, n_eq, cε_eq]
lemma r_eq : r (toData x) = Discrete.r x := by
  simp [r, Discrete.r, toData]

lemma pairValue_eq (a b : Fin x.n) (hab : a < b) (ω : ℕ → Bool) (off : ℕ) :
    Discrete.pairValue x ⟨{a, b}, Finset.card_pair (ne_of_lt hab)⟩ ω off =
      pairValue (toData x) a.val b.val ω off := by
  have h := runChain_eq x a b hab ω off
  unfold Discrete.pairValue pairValue
  simp only
  rw [← h, K_eq]

lemma sampleValue_eq (ω : ℕ → Bool) (off : ℕ) :
    Discrete.sampleValue x ω off = sampleValue (toData x) ω off := by
  unfold Discrete.sampleValue sampleValue
  rw [list_sum_flatMap, n_eq, list_sum_range, Finset.sum_range]
  apply Finset.sum_congr rfl
  intro a _
  rw [list_sum_range, Finset.sum_range]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hab : a < b
  · rw [dif_pos hab, if_pos (show a.val < b.val from hab), pairValue_eq x a b hab, chainBits_eq]
  · rw [dif_neg hab, if_neg (show ¬ a.val < b.val from hab)]

lemma batchAverage_eq (ω : ℕ → Bool) (j : ℕ) :
    Discrete.batchAverage x ω j = batchAverage (toData x) ω j := by
  unfold Discrete.batchAverage batchAverage
  rw [list_sum_range, S_eq, sampleBits_eq]
  simp only [sampleValue_eq]

lemma median_eq (ω : ℕ → Bool) : Discrete.median x ω = median (toData x) ω := by
  unfold Discrete.median median
  rw [r_eq]
  congr 3
  funext j
  exact batchAverage_eq x ω j

theorem output_eq (ω : ℕ → Bool) : Discrete.output x ω = output (toData x) ω := by
  unfold Discrete.output output
  rw [median_eq]

end HypergraphUnreliability.FPRAS.DData.Equiv

theorem solution (x : HypergraphUnreliability.FPRAS.RawInstance) (ω : ℕ → Bool) :
    HypergraphUnreliability.FPRAS.Discrete.output x ω =
      HypergraphUnreliability.FPRAS.DData.output (HypergraphUnreliability.FPRAS.Parse.toData x) ω :=
  HypergraphUnreliability.FPRAS.DData.Equiv.output_eq x ω
