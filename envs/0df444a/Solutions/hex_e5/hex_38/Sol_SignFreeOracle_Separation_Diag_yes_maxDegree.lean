-- Prove2me | solution 1 for SignFreeOracle.Separation.Diag.yes_maxDegree
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:02:16.37423+00:00
-- url     : https://prove2.me/submissions/3ff1f3e7-dd96-4f6b-b4c4-ed7634dc0384

import Definitions.hex_f2.hex_29.Def_SignFreeOracle_Separation_Family

set_option autoImplicit false

namespace YESLib
open SignFreeOracle.Separation

/-- incidence count (with multiplicity) of `v` in an edge list -/
def cnt (E : List (ℕ × ℕ)) (v : ℕ) : ℕ := E.countP (fun e => decide (e.1 = v ∨ e.2 = v))

theorem cnt_nil (v : ℕ) : cnt [] v = 0 := rfl

theorem cnt_cons (e : ℕ × ℕ) (E : List (ℕ × ℕ)) (v : ℕ) :
    cnt (e :: E) v = cnt E v + (if e.1 = v ∨ e.2 = v then 1 else 0) := by
  unfold cnt; rw [List.countP_cons]; simp

theorem cnt_append (E F : List (ℕ × ℕ)) (v : ℕ) : cnt (E ++ F) v = cnt E v + cnt F v := by
  unfold cnt; rw [List.countP_append]

theorem cnt_shift_lt (o : ℕ) (E : List (ℕ × ℕ)) (v : ℕ) (h : v < o) :
    cnt (E.map fun e => (o + e.1, o + e.2)) v = 0 := by
  unfold cnt
  rw [List.countP_eq_zero]
  intro a ha
  simp only [List.mem_map] at ha
  obtain ⟨e, -, rfl⟩ := ha
  simp only [decide_eq_true_eq, not_or]
  omega

theorem cnt_shift_ge (o : ℕ) (E : List (ℕ × ℕ)) (v : ℕ) (h : o ≤ v) :
    cnt (E.map fun e => (o + e.1, o + e.2)) v = cnt E (v - o) := by
  unfold cnt
  rw [List.countP_map]
  apply List.countP_congr
  intro e _
  simp only [Function.comp_apply, decide_eq_true_eq]
  omega

structure Good (b : ℕ) (T : TreeShape) : Prop where
  size_pos : 1 ≤ T.size
  out : ∀ v, T.size ≤ v → cnt T.edges v = 0
  root : cnt T.edges 0 + 1 ≤ b
  other : ∀ v, v ≠ 0 → cnt T.edges v ≤ b

theorem place_good (b : ℕ) (hb : 1 ≤ b) : ∀ (ts : List TreeShape) (o : ℕ), 1 ≤ o →
    (∀ t ∈ ts, Good b t) →
    cnt (placeChildren o ts).1 0 = ts.length ∧
    (∀ v, v ≠ 0 → cnt (placeChildren o ts).1 v ≤ b) ∧
    (∀ v, v ≠ 0 → v < o → cnt (placeChildren o ts).1 v = 0) ∧
    (∀ v, o + (ts.map TreeShape.size).sum ≤ v → cnt (placeChildren o ts).1 v = 0) := by
  intro ts
  induction ts with
  | nil =>
    intro o _ _
    simp [placeChildren, cnt_nil]
  | cons t ts ih =>
    intro o ho hg
    have ht := hg t (by simp)
    obtain ⟨i1, i2, i3, i4⟩ := ih (o + t.size) (by omega) (fun t' h' => hg t' (by simp [h']))
    have hP : ∀ v, cnt (placeChildren o (t :: ts)).1 v =
        cnt (placeChildren (o + t.size) ts).1 v + cnt (t.edges.map fun e => (o + e.1, o + e.2)) v +
          (if 0 = v ∨ o = v then 1 else 0) := by
      intro v
      simp only [placeChildren, List.cons_append, cnt_cons, cnt_append]
      ring
    have hs := ht.size_pos
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hP, i1, cnt_shift_lt _ _ _ (by omega)]
      simp
    · intro v hv
      rw [hP]
      by_cases hvo : v < o
      · rw [cnt_shift_lt _ _ _ hvo, i3 v hv (by omega)]
        have hne : ¬ (0 = v ∨ o = v) := by omega
        rw [if_neg hne]; omega
      · rw [cnt_shift_ge _ _ _ (by omega)]
        by_cases hv2 : v < o + t.size
        · rw [i3 v hv hv2]
          by_cases hvo' : v = o
          · subst hvo'
            have := ht.root
            rw [if_pos (Or.inr rfl), Nat.sub_self]; omega
          · have hne : ¬ (0 = v ∨ o = v) := by omega
            have := ht.other (v - o) (by omega)
            rw [if_neg hne]; omega
        · rw [ht.out (v - o) (by omega)]
          have hne : ¬ (0 = v ∨ o = v) := by omega
          have := i2 v hv
          rw [if_neg hne]; omega
    · intro v hv hvo
      rw [hP, cnt_shift_lt _ _ _ hvo, i3 v hv (by omega)]
      have : ¬ (0 = v ∨ o = v) := by omega
      simp [this]
    · intro v hv
      simp only [List.map_cons, List.sum_cons] at hv
      rw [hP, cnt_shift_ge _ _ _ (by omega), ht.out (v - o) (by omega), i4 v (by omega)]
      have : ¬ (0 = v ∨ o = v) := by omega
      simp [this]

theorem treeNode_good (b : ℕ) (hb : 1 ≤ b) (m : Bool) (cs : List TreeShape)
    (hcs : ∀ t ∈ cs, Good b t) (hlen : cs.length + 1 ≤ b) : Good b (treeNode m cs) := by
  obtain ⟨i1, i2, -, i4⟩ := place_good b hb cs 1 le_rfl hcs
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [treeNode]
  · intro v hv
    exact i4 v hv
  · show cnt (placeChildren 1 cs).1 0 + 1 ≤ b
    rw [i1]; exact hlen
  · intro v hv
    exact i2 v hv

theorem pd_good (b : ℕ) (hb : 1 ≤ b) (br : ℕ) (att : List TreeShape)
    (hatt : ∀ t ∈ att, Good b t) (hlen : br + att.length + 1 ≤ b) :
    ∀ d, Good b (perfectDecorated br att d) := by
  intro d
  induction d with
  | zero =>
    simp only [perfectDecorated]
    exact treeNode_good b hb true [] (by simp) (by simpa using hb)
  | succ d ih =>
    simp only [perfectDecorated]
    apply treeNode_good b hb false
    · intro t ht
      rcases List.mem_append.1 ht with h | h
      · rw [List.eq_of_mem_replicate h]; exact ih
      · exact hatt t h
    · simpa using hlen

theorem length_flatMap_rep {α β : Type} (s : ℕ) (f : α → β) :
    ∀ l : List α, (l.flatMap fun t => List.replicate s (f t)).length = s * l.length := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]; ring

theorem sum_flatMap_rep (s : ℕ) (f : TreeShape → TreeShape) (hf : ∀ t, (f t).size = t.size) :
    ∀ l : List TreeShape, ((l.flatMap fun t => List.replicate s (f t)).map TreeShape.size).sum =
      s * (l.map TreeShape.size).sum := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih, hf]; ring

theorem treeList_succ (n k : ℕ) : treeList n (k + 1) = treeList n k ++
    [perfectDecorated (SignFreeOracle.Separation.degree n (k + 1) - 1)
      ((treeList n k).flatMap fun t => List.replicate (Nat.sqrt n) {t with marked := []})
      (depth n (k + 1))] := by
  rw [treeList]

theorem treeList_length (n : ℕ) : ∀ k, (treeList n k).length = k := by
  intro k
  induction k with
  | zero => simp [treeList]
  | succ k ih => rw [treeList_succ]; simp [ih]

theorem treeList_good (n : ℕ) (hn : Nat.sqrt n * Nat.sqrt n = n) :
    ∀ k, k + 1 ≤ Nat.sqrt n → ∀ t ∈ treeList n k, Good (2 * n - Nat.sqrt n) t := by
  intro k
  induction k with
  | zero => intro _ t ht; simp [treeList] at ht
  | succ k ih =>
    intro hk t ht
    rw [treeList_succ] at ht
    rcases List.mem_append.1 ht with h | h
    · exact ih (by omega) t h
    · rw [List.mem_singleton] at h
      subst h
      set s := Nat.sqrt n
      have h2 : (k + 2) * s ≤ s * s := Nat.mul_le_mul_right s (by omega)
      have h3 : (k + 2) * s = k * s + 2 * s := by ring
      have h4 : (k + 1) * s = k * s + s := by ring
      have hs1 : 1 ≤ s := by
        rcases Nat.eq_zero_or_pos s with h0 | h0
        · omega
        · exact h0
      apply pd_good _ (by omega)
      · intro t ht
        rcases List.mem_flatMap.1 ht with ⟨t', ht', ht2⟩
        rw [List.eq_of_mem_replicate ht2]
        have g := ih (by omega) t' ht'
        exact ⟨g.1, g.2, g.3, g.4⟩
      · rw [length_flatMap_rep, treeList_length]
        unfold SignFreeOracle.Separation.degree
        rw [h4, Nat.mul_comm s k]
        omega


theorem baseForest_good (n : ℕ) (hn : Nat.sqrt n * Nat.sqrt n = n) (hs : 1 ≤ Nat.sqrt n) :
    ∀ t ∈ baseForest n, Good (2 * n - Nat.sqrt n) t := by
  intro t ht
  unfold baseForest at ht
  rcases List.mem_flatMap.1 ht with ⟨t', ht', h2⟩
  rw [List.eq_of_mem_replicate h2]
  exact treeList_good n hn _ (by omega) t' ht'

theorem baseForest_length (n : ℕ) : (baseForest n).length = Nat.sqrt n * (Nat.sqrt n - 1) := by
  unfold baseForest
  rw [length_flatMap_rep (Nat.sqrt n) (fun t => t), treeList_length]

/-- translation of local forest indices for base vertex `u` -/
def tr (NB F u j : ℕ) : ℕ := if j = 0 then u else NB + u * F + j - 1

theorem decorationEdges_eq (n NB : ℕ) : decorationEdges n NB = (List.range NB).flatMap fun u =>
    (placeChildren 1 (baseForest n)).1.map fun e => (tr NB (forestSize n) u e.1, tr NB (forestSize n) u e.2) :=
  rfl

theorem cnt_flatMap (l : List ℕ) (f : ℕ → List (ℕ × ℕ)) (v : ℕ) :
    cnt (l.flatMap f) v = (l.map fun u => cnt (f u) v).sum := by
  unfold cnt; rw [List.countP_flatMap]; rfl

theorem sum_le_of_unique (b : ℕ) (g : ℕ → ℕ) : ∀ (l : List ℕ), l.Nodup →
    (∀ u ∈ l, ∀ u' ∈ l, g u ≠ 0 → g u' ≠ 0 → u = u') → (∀ u ∈ l, g u ≤ b) →
    (l.map g).sum ≤ b := by
  intro l
  induction l with
  | nil => intro _ _ _; simp
  | cons a l ih =>
    intro hl huniq hb
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.sum_cons]
    by_cases ha : g a = 0
    · rw [ha, zero_add]
      exact ih hl.2 (fun u hu u' hu' => huniq u (by simp [hu]) u' (by simp [hu'])) (fun u hu => hb u (by simp [hu]))
    · have h0 : (l.map g).sum = 0 := by
        apply List.sum_eq_zero
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨u, hu, rfl⟩ := hx
        by_contra hne
        have := huniq a (by simp) u (by simp [hu]) ha hne
        subst this
        exact hl.1 hu
      rw [h0, add_zero]
      exact hb a (by simp)

theorem cnt_tr (NB F u : ℕ) (E : List (ℕ × ℕ)) (v : ℕ) :
    cnt (E.map fun e => (tr NB F u e.1, tr NB F u e.2)) v =
      E.countP (fun e => decide (tr NB F u e.1 = v ∨ tr NB F u e.2 = v)) := by
  unfold cnt; rw [List.countP_map]; rfl

theorem cnt_dec_low (n NB : ℕ) (v : ℕ) (hv : v < NB) :
    cnt (decorationEdges n NB) v ≤ cnt (placeChildren 1 (baseForest n)).1 0 := by
  rw [decorationEdges_eq, cnt_flatMap]
  have hg : ∀ u, cnt (((placeChildren 1 (baseForest n)).1).map fun e =>
      (tr NB (forestSize n) u e.1, tr NB (forestSize n) u e.2)) v =
      if u = v then cnt (placeChildren 1 (baseForest n)).1 0 else 0 := by
    intro u
    rw [cnt_tr]
    have key : ∀ j, tr NB (forestSize n) u j = v ↔ (j = 0 ∧ u = v) := by
      intro j; unfold tr; split_ifs <;> omega
    split_ifs with huv
    · unfold cnt
      apply List.countP_congr
      intro e _
      simp only [decide_eq_true_eq, key]
      tauto
    · rw [List.countP_eq_zero]
      intro e _
      simp only [decide_eq_true_eq, key]
      tauto
  apply sum_le_of_unique _ _ _ List.nodup_range
  · intro u _ u' _ h1 h2
    rw [hg] at h1 h2
    split_ifs at h1 h2 with e1 e2 <;> omega
  · intro u _
    rw [hg]; split_ifs <;> omega

theorem cnt_dec_high (n NB : ℕ) (hn : Nat.sqrt n * Nat.sqrt n = n) (hs : 1 ≤ Nat.sqrt n)
    (v : ℕ) (hv : NB ≤ v) :
    cnt (decorationEdges n NB) v ≤ 2 * n - Nat.sqrt n := by
  have hb1 : 1 ≤ 2 * n - Nat.sqrt n := by
    have := Nat.le_mul_self (Nat.sqrt n); omega
  obtain ⟨-, i2, -, i4⟩ := place_good _ hb1 (baseForest n) 1 le_rfl (baseForest_good n hn hs)
  set F := forestSize n with hF
  have i4' : ∀ j, 1 + F ≤ j → cnt (placeChildren 1 (baseForest n)).1 j = 0 := i4
  rw [decorationEdges_eq, cnt_flatMap]
  set E := (placeChildren 1 (baseForest n)).1
  have hg : ∀ u, u < NB → cnt (E.map fun e => (tr NB F u e.1, tr NB F u e.2)) v =
      if NB + u * F ≤ v then cnt E (v + 1 - NB - u * F) else 0 := by
    intro u hu
    rw [cnt_tr]
    have key : ∀ j, tr NB F u j = v ↔ (NB + u * F ≤ v ∧ j = v + 1 - NB - u * F) := by
      intro j; unfold tr; split_ifs <;> omega
    split_ifs with huv
    · unfold cnt
      apply List.countP_congr
      intro e _
      simp only [decide_eq_true_eq, key]
      tauto
    · rw [List.countP_eq_zero]
      intro e _
      simp only [decide_eq_true_eq, key]
      tauto
  have hnz : ∀ u, u < NB → cnt (E.map fun e => (tr NB F u e.1, tr NB F u e.2)) v ≠ 0 →
      u = (v - NB) / F := by
    intro u hu h
    rw [hg u hu] at h
    split_ifs at h with h1
    · by_cases h2 : 1 + F ≤ v + 1 - NB - u * F
      · exact absurd (i4' _ h2) h
      · symm
        apply Nat.div_eq_of_lt_le
        · omega
        · rw [Nat.add_mul, one_mul]; omega
    · exact absurd rfl h
  apply sum_le_of_unique _ _ _ List.nodup_range
  · intro u hu u' hu' h1 h2
    rw [List.mem_range] at hu hu'
    rw [hnz u hu h1, hnz u' hu' h2]
  · intro u hu
    rw [List.mem_range] at hu
    rw [hg u hu]
    split_ifs with h1
    · exact i2 _ (by omega)
    · omega

theorem card_dpart (M : ℕ) (E : List (ℕ × ℕ)) (v : ℕ) :
    (Finset.univ.filter (fun w : Fin M => w.val ≠ v ∧ ((v, w.val) ∈ E ∨ (w.val, v) ∈ E))).card
      ≤ cnt E v := by
  classical
  rw [← Finset.card_map Fin.valEmbedding]
  calc _ ≤ ((E.filter (fun e => decide (e.1 = v ∨ e.2 = v))).toFinset.image
          (fun e => if e.1 = v then e.2 else e.1)).card := by
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.valEmbedding_apply] at hx
        obtain ⟨w, ⟨hwv, hw⟩, rfl⟩ := hx
        simp only [Finset.mem_image, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        rcases hw with hw | hw
        · exact ⟨(v, w.val), ⟨hw, Or.inl rfl⟩, by simp⟩
        · exact ⟨(w.val, v), ⟨hw, Or.inr rfl⟩, by simp [hwv]⟩
    _ ≤ (E.filter (fun e => decide (e.1 = v ∨ e.2 = v))).toFinset.card := Finset.card_image_le
    _ ≤ (E.filter (fun e => decide (e.1 = v ∨ e.2 = v))).length := List.toFinset_card_le _
    _ = cnt E v := by unfold cnt; rw [List.countP_eq_length_filter]

theorem yes_deg (n NB : ℕ) (B : SimpleGraph (Fin NB)) (hn : Nat.sqrt n * Nat.sqrt n = n)
    (hs : 1 ≤ Nat.sqrt n) (hB : ∀ v, Nat.card {u : Fin NB // B.Adj v u} = n)
    (v : Fin (2 ^ bits n)) :
    Nat.card {w : Fin (2 ^ bits n) // (yesGraph n NB B).Adj v w} ≤ 2 * n - Nat.sqrt n := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  set Bp : Fin (2 ^ bits n) → Prop := fun w =>
    ∃ (hu : v.val < NB) (hw : w.val < NB), B.Adj ⟨v.val, hu⟩ ⟨w.val, hw⟩
  set Dp : Fin (2 ^ bits n) → Prop := fun w =>
    w.val ≠ v.val ∧ ((v.val, w.val) ∈ decorationEdges n NB ∨ (w.val, v.val) ∈ decorationEdges n NB)
  have hsub : Finset.univ.filter (fun w => (yesGraph n NB B).Adj v w) ⊆
      Finset.univ.filter Bp ∪ Finset.univ.filter Dp := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Bp, Dp]
    obtain ⟨hne, h⟩ := hw
    have hne' : w.val ≠ v.val := fun h => hne (Fin.ext h.symm)
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr ⟨hne', Or.inl h⟩
    · exact Or.inr ⟨hne', Or.inr h⟩
  have hD : (Finset.univ.filter Dp).card ≤ cnt (decorationEdges n NB) v.val :=
    card_dpart (2 ^ bits n) (decorationEdges n NB) v.val
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  by_cases hv : v.val < NB
  · have hB1 : (Finset.univ.filter Bp).card ≤ n := by
      have hpos : 0 < NB := by omega
      have hcard : (Finset.univ.filter (fun u => B.Adj ⟨v.val, hv⟩ u)).card = n := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact hB _
      refine le_trans ?_ hcard.le
      apply Finset.card_le_card_of_injOn (fun w => (⟨w.val % NB, Nat.mod_lt _ hpos⟩ : Fin NB))
      · intro w hw
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Bp] at hw
        obtain ⟨_, hw', hadj⟩ := hw
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        have : (⟨w.val % NB, Nat.mod_lt _ hpos⟩ : Fin NB) = ⟨w.val, hw'⟩ := Fin.ext (Nat.mod_eq_of_lt hw')
        rw [this]; exact hadj
      · intro w hw w' hw' h
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Bp] at hw hw'
        obtain ⟨_, hw1, -⟩ := hw
        obtain ⟨_, hw1', -⟩ := hw'
        simp only [Fin.mk.injEq] at h
        rw [Nat.mod_eq_of_lt hw1, Nat.mod_eq_of_lt hw1'] at h
        exact Fin.ext h
    have hlow := cnt_dec_low n NB v.val hv
    have hb1 : 1 ≤ 2 * n - Nat.sqrt n := by
      have := Nat.le_mul_self (Nat.sqrt n); omega
    obtain ⟨i1, -, -, -⟩ := place_good _ hb1 (baseForest n) 1 le_rfl (baseForest_good n hn hs)
    rw [i1, baseForest_length, Nat.mul_sub_one] at hlow
    have := Nat.le_mul_self (Nat.sqrt n)
    omega
  · have hB0 : Finset.univ.filter Bp = ∅ := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, Bp]
      rintro ⟨h, -⟩
      exact hv h
    rw [hB0, Finset.card_empty, zero_add]
    exact hD.trans (cnt_dec_high n NB hn hs v.val (by omega))

theorem yes_maxDeg (n NB : ℕ) (B : SimpleGraph (Fin NB)) (hn : Nat.sqrt n * Nat.sqrt n = n)
    (hs : 1 ≤ Nat.sqrt n) (hB : ∀ v, Nat.card {u : Fin NB // B.Adj v u} = n) :
    maxDegree (yesGraph n NB B) ≤ 2 * n - Nat.sqrt n := by
  unfold maxDegree
  exact ciSup_le' (fun v => yes_deg n NB B hn hs hB v)

end YESLib

theorem solution : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → SignFreeOracle.Separation.Admissible n →
    ∀ (NB : ℕ) (B : SimpleGraph (Fin NB)), SignFreeOracle.Separation.BaseConditions n NB B →
      SignFreeOracle.Separation.maxDegree (SignFreeOracle.Separation.yesGraph n NB B) ≤
        2 * n - Nat.sqrt n := by
  refine ⟨0, fun n _ hA NB B hB => ?_⟩
  have hs : 1 ≤ Nat.sqrt n := by
    rcases Nat.eq_zero_or_pos (Nat.sqrt n) with h | h
    · have := hA.2.1; rw [h] at this; have := hA.1; omega
    · exact h
  exact YESLib.yes_maxDeg n NB B hA.2.1 hs hB.2.1
