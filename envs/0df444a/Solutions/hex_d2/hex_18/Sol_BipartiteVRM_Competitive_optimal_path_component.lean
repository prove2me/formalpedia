-- Prove2me | solution 1 for BipartiteVRM.Competitive.optimal_path_component
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:34:28.151584+00:00
-- url     : https://prove2.me/submissions/af7e10bc-00dd-4275-8901-85c6fa49e180

import Theorems.hex_66.hex_b7.Thm_BipartiteVRM_Competitive_Proof_stable_facts

set_option autoImplicit false

open Classical
open BipartiteVRM.Competitive

namespace WALKO

theorem fst_uniq {R S : Finset ℕ} {M : Matching} (hM : IsMatching R S M) :
    ∀ e ∈ M, ∀ e' ∈ M, e.1 = e'.1 → e = e' := hM.2.1

theorem snd_uniq {R S : Finset ℕ} {M : Matching} (hM : IsMatching R S M) :
    ∀ e ∈ M, ∀ e' ∈ M, e.2 = e'.2 → e = e' := hM.2.2

theorem mem_RS {R S : Finset ℕ} {M : Matching} (hM : IsMatching R S M) :
    ∀ e ∈ M, e.1 ∈ R ∧ e.2 ∈ S := fun e he => (hM.1 e he).2

theorem requestMate_some {R S : Finset ℕ} {M : Matching} (hM : IsMatching R S M) {r s : ℕ}
    (h : (r, s) ∈ M) : requestMate M r = some s := by
  unfold requestMate
  have : M.filter (fun e => e.1 = r) = {(r, s)} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨he, hr⟩; exact fst_uniq hM e he (r, s) h hr
    · rintro rfl; exact ⟨h, rfl⟩
  rw [this]; simp

theorem serverMate_some {R S : Finset ℕ} {M : Matching} (hM : IsMatching R S M) {r s : ℕ}
    (h : (r, s) ∈ M) : serverMate M s = some r := by
  unfold serverMate
  have : M.filter (fun e => e.2 = s) = {(r, s)} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨he, hr⟩; exact snd_uniq hM e he (r, s) h hr
    · rintro rfl; exact ⟨h, rfl⟩
  rw [this]; simp

theorem serverMate_none {M : Matching} {s : ℕ} (h : ∀ x, (x, s) ∉ M) :
    serverMate M s = none := by
  unfold serverMate
  have : M.filter (fun e => e.2 = s) = ∅ := by
    ext e
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro he hs
    exact h e.1 (by rw [← hs]; exact he)
  rw [this]; simp

theorem serverMate_spec {M : Matching} {s x : ℕ} (h : serverMate M s = some x) :
    (x, s) ∈ M := by
  unfold serverMate at h
  rcases hl : (M.filter (fun e => e.2 = s)).toList with _ | ⟨e, l⟩
  · rw [hl] at h; simp at h
  · rw [hl] at h
    simp at h
    have : e ∈ M.filter (fun e => e.2 = s) := by
      rw [← Finset.mem_toList, hl]; simp
    rw [Finset.mem_filter] at this
    rw [← h, ← this.2]; exact this.1

theorem sat_inl {M : Matching} {q : ℕ} : saturated M (.inl q) ↔ ∃ s, (q, s) ∈ M := by
  simp [saturated]

theorem sat_inr {M : Matching} {s : ℕ} : saturated M (.inr s) ↔ ∃ q, (q, s) ∈ M := by
  simp [saturated]

theorem pathEdges_cons_cons (u v : Vertex) (L : List Vertex) (e : Edge)
    (h : pairEdge u v = some e) : pathEdges (u :: v :: L) = insert e (pathEdges (v :: L)) := by
  simp [pathEdges, h]

theorem pathEdges_single (u : Vertex) : pathEdges [u] = ∅ := by
  simp [pathEdges]

theorem lastEdge_cons3 (a b c : Vertex) (L : List Vertex) :
    lastEdge (a :: b :: c :: L) = lastEdge (b :: c :: L) := by
  simp [lastEdge, List.zip_cons_cons]

def Back (M Mstar : Matching) (q x : ℕ) : Prop := ∃ s, (q, s) ∈ M ∧ (x, s) ∈ Mstar

theorem back_func {R S : Finset ℕ} {M Mstar : Matching} (hM : IsMatching R S M)
    (hMs : IsMatching R S Mstar) {q x y : ℕ} (hx : Back M Mstar q x) (hy : Back M Mstar q y) :
    x = y := by
  obtain ⟨s, h1, h2⟩ := hx
  obtain ⟨s', h1', h2'⟩ := hy
  have hs : s = s' := congrArg Prod.snd (fst_uniq hM _ h1 _ h1' rfl)
  subst hs
  exact congrArg Prod.fst (snd_uniq hMs _ h2 _ h2' rfl)

theorem rtg_terminal {R S : Finset ℕ} {M Mstar : Matching} (hM : IsMatching R S M)
    (hMs : IsMatching R S Mstar) {q a b : ℕ}
    (ha : Relation.ReflTransGen (Back M Mstar) q a) (hb : Relation.ReflTransGen (Back M Mstar) q b)
    (ta : ∀ x, ¬ Back M Mstar a x) (tb : ∀ x, ¬ Back M Mstar b x) : a = b := by
  induction ha using Relation.ReflTransGen.head_induction_on with
  | refl =>
    rcases Relation.ReflTransGen.cases_head hb with h | ⟨c, hc, _⟩
    · exact h
    · exact absurd hc (ta c)
  | head hqc _ ih =>
    rcases Relation.ReflTransGen.cases_head hb with h | ⟨d, hd, hdb⟩
    · subst h; exact absurd hqc (tb _)
    · have := back_func hM hMs hqc hd
      subst this
      exact ih hdb

theorem walk_succ_none {M Mstar : Matching} (m p s : ℕ) (h1 : requestMate Mstar p = some s)
    (h2 : serverMate M s = none) : optimalWalk M Mstar (m + 1) p = [.inl p, .inr s] := by
  simp [optimalWalk, h1, h2]

theorem walk_succ_some {M Mstar : Matching} (m p s p' : ℕ) (h1 : requestMate Mstar p = some s)
    (h2 : serverMate M s = some p') :
    optimalWalk M Mstar (m + 1) p = .inl p :: .inr s :: optimalWalk M Mstar m p' := by
  simp [optimalWalk, h1, h2]

theorem general (R S : Finset ℕ) (M Mstar : Matching)
    (hM : IsMatching R S M) (hMs : IsMatching R S Mstar)
    (hR : Mstar.image Prod.fst = R) (r : ℕ) (hfree : ¬ saturated M (.inl r)) :
    ∀ (n : ℕ) (T : Finset ℕ) (p : ℕ), T ⊆ R → p ∈ R → p ∉ T →
      (∀ q ∈ insert p T, q ≠ r → ∃ q' ∈ T, Back M Mstar q q') →
      T.card + n = R.card + 1 →
      let W := optimalWalk M Mstar n p
      W.Nodup ∧
      (∀ q, (Sum.inl q : Vertex) ∈ W → q ∉ T ∧ Relation.ReflTransGen (Back M Mstar) q p) ∧
      (∀ s', (Sum.inr s' : Vertex) ∈ W → ∃ q, (q, s') ∈ Mstar ∧ q ∉ T) ∧
      W.head? = some (.inl p) ∧ 2 ≤ W.length ∧
      (∃ se, W.getLast? = some (.inr se) ∧ se ∈ S ∧ ¬ saturated M (.inr se) ∧
        (∀ v ∈ W, v = .inl p ∨ v = .inr se ∨ saturated M v) ∧
        ∃ q, lastEdge W = some (q, se) ∧ (q, se) ∈ Mstar ∧ (Sum.inl q : Vertex) ∈ W) ∧
      pathEdges W ⊆ (M \ Mstar) ∪ (Mstar \ M) ∧
      (∀ A : Finset Vertex, (∀ v ∈ W, v ∈ A) → W.IsChain (residualArc A M)) ∧
      (∀ e ∈ pathEdges W, (Sum.inl e.1 : Vertex) ∈ W ∧ (Sum.inr e.2 : Vertex) ∈ W) ∧
      (∀ f : Vertex → ℝ, ∀ v ∈ W,
        |f (.inl p) - f v| ≤ ∑ e ∈ pathEdges W, |f (.inl e.1) - f (.inr e.2)|) ∧
      (∀ q, (Sum.inl q : Vertex) ∈ W → q ∈ R) ∧ (∀ s', (Sum.inr s' : Vertex) ∈ W → s' ∈ S) ∧
      (∀ v ∈ W, ∀ e ∈ (M \ Mstar) ∪ (Mstar \ M), (v = .inl e.1 ∨ v = .inr e.2) →
        e ∈ pathEdges W ∨ (e ∈ M ∧ e.1 = p)) := by
  intro n
  induction n with
  | zero =>
    intro T p hT hp hpT _ hcard
    exfalso
    have := Finset.card_le_card (Finset.insert_subset hp hT)
    rw [Finset.card_insert_of_notMem hpT] at this
    omega
  | succ m ih =>
    intro T p hT hp hpT hch hcard
    -- the M*-mate of p
    obtain ⟨s, hps⟩ : ∃ s, (p, s) ∈ Mstar := by
      rw [← hR] at hp
      obtain ⟨e, he, hep⟩ := Finset.mem_image.mp hp
      exact ⟨e.2, by rw [← hep]; exact he⟩
    have hreq : requestMate Mstar p = some s := requestMate_some hMs hps
    have hsS : s ∈ S := (mem_RS hMs _ hps).2
    have hpsM : (p, s) ∉ M := by
      intro hin
      by_cases hpr : p = r
      · subst hpr; exact hfree (sat_inl.mpr ⟨s, hin⟩)
      · obtain ⟨q', hq'T, s'', h1, h2⟩ := hch p (Finset.mem_insert_self _ _) hpr
        have : s = s'' := congrArg Prod.snd (fst_uniq hM _ hin _ h1 rfl)
        subst this
        have : q' = p := congrArg Prod.fst (snd_uniq hMs _ h2 _ hps rfl)
        subst this
        exact hpT hq'T
    have term_nonneg : ∀ (f : Vertex → ℝ) (F : Matching),
        0 ≤ ∑ e ∈ F, |f (.inl e.1) - f (.inr e.2)| :=
      fun f F => Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    rcases hsm : serverMate M s with _ | p'
    · -- terminal case
      have hW := walk_succ_none (M := M) m p s hreq hsm
      have hnoM : ∀ x, (x, s) ∉ M := by
        intro x hx; rw [serverMate_some hM hx] at hsm; simp at hsm
      have hpe : pathEdges [Sum.inl p, Sum.inr s] = {(p, s)} := by
        rw [pathEdges_cons_cons _ _ _ (p, s) rfl, pathEdges_single]; rfl
      simp only [hW]
      refine ⟨by simp, ?_, ?_, by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro q hq
        simp at hq
        subst hq; exact ⟨hpT, Relation.ReflTransGen.refl⟩
      · intro s' hs'
        simp at hs'
        subst hs'; exact ⟨p, hps, hpT⟩
      · refine ⟨s, by simp, hsS, fun h => ?_, ?_, p, ?_, hps, by simp⟩
        · obtain ⟨x, hx⟩ := sat_inr.mp h; exact hnoM x hx
        · intro v hv; simp at hv; rcases hv with h | h <;> simp [h]
        · simp [lastEdge, pairEdge]
      · rw [hpe]; intro e he
        simp at he; subst he
        simp [hps, hpsM]
      · intro A hA
        rw [List.isChain_pair]
        exact ⟨hA _ (by simp), hA _ (by simp), hpsM⟩
      · rw [hpe]; intro e he; simp at he; subst he; simp
      · intro f v hv
        rw [hpe, Finset.sum_singleton]
        simp at hv
        rcases hv with h | h
        · subst h; simp
        · subst h; exact le_refl _
      · intro q hq; simp at hq; subst hq; exact hp
      · intro s' hs'; simp at hs'; subst hs'; exact hsS
      · rintro v hv ⟨a, b⟩ he hinc
        rw [hpe]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases Finset.mem_union.mp he with he | he
        · rcases hv with rfl | rfl
          · simp at hinc; subst hinc; right; exact ⟨(Finset.mem_sdiff.mp he).1, rfl⟩
          · simp at hinc; subst hinc; exact absurd (Finset.mem_sdiff.mp he).1 (hnoM a)
        · have he1 := (Finset.mem_sdiff.mp he).1
          left; rw [Finset.mem_singleton]
          rcases hv with rfl | rfl
          · simp at hinc; subst hinc; exact fst_uniq hMs _ he1 _ hps rfl
          · simp at hinc; subst hinc; exact snd_uniq hMs _ he1 _ hps rfl
    · -- continue to p'
      have hW := walk_succ_some (M := M) m p s p' hreq hsm
      have hp's : (p', s) ∈ M := serverMate_spec hsm
      have hp'R : p' ∈ R := (mem_RS hM _ hp's).1
      have hp'r : p' ≠ r := by
        intro h; subst h; exact hfree (sat_inl.mpr ⟨s, hp's⟩)
      have hp'p : p' ≠ p := by
        intro h; subst h; exact hpsM hp's
      have hp'T : p' ∉ T := by
        intro hin
        obtain ⟨q', hq'T, s'', h1, h2⟩ := hch p' (Finset.mem_insert_of_mem hin) hp'r
        have : s = s'' := congrArg Prod.snd (fst_uniq hM _ hp's _ h1 rfl)
        subst this
        have : q' = p := congrArg Prod.fst (snd_uniq hMs _ h2 _ hps rfl)
        subst this
        exact hpT hq'T
      have hp'T' : p' ∉ insert p T := by
        rw [Finset.mem_insert]; push Not; exact ⟨hp'p, hp'T⟩
      have hback : Back M Mstar p' p := ⟨s, hp's, hps⟩
      have hch' : ∀ q ∈ insert p' (insert p T), q ≠ r → ∃ q' ∈ insert p T, Back M Mstar q q' := by
        intro q hq hqr
        rcases Finset.mem_insert.mp hq with h | h
        · subst h; exact ⟨p, Finset.mem_insert_self _ _, hback⟩
        · obtain ⟨q', hq', hb⟩ := hch q h hqr
          exact ⟨q', Finset.mem_insert_of_mem hq', hb⟩
      have hcard' : (insert p T).card + m = R.card + 1 := by
        rw [Finset.card_insert_of_notMem hpT]; omega
      obtain ⟨c1, c2, c3, c4, c5, ⟨se, g1, g2, g3, g4, q0, g5, g6, g7⟩, c6, c7, c8, c9, c10a,
          c10b, c11⟩ :=
        ih (insert p T) p' (Finset.insert_subset hp hT) hp'R hp'T' hch' hcard'
      set rest := optimalWalk M Mstar m p' with hrest
      obtain ⟨a, L, hrL⟩ : ∃ a L, rest = a :: L := by
        cases h : rest with
        | nil => rw [h] at c5; simp at c5
        | cons a L => exact ⟨a, L, rfl⟩
      have ha : a = .inl p' := by rw [hrL] at c4; simpa using c4
      subst ha
      have hpnot : (Sum.inl p : Vertex) ∉ rest := by
        intro h; exact (c2 p h).1 (Finset.mem_insert_self _ _)
      have hsnot : (Sum.inr s : Vertex) ∉ rest := by
        intro h
        obtain ⟨q, hq, hqT⟩ := c3 s h
        have : q = p := congrArg Prod.fst (snd_uniq hMs _ hq _ hps rfl)
        subst this; exact hqT (Finset.mem_insert_self _ _)
      have hp'sMs : (p', s) ∉ Mstar := by
        intro h
        exact hp'p (congrArg Prod.fst (snd_uniq hMs _ h _ hps rfl))
      have hpe : pathEdges (Sum.inl p :: Sum.inr s :: rest) =
          insert (p, s) (insert (p', s) (pathEdges rest)) := by
        rw [pathEdges_cons_cons _ _ _ (p, s) rfl, hrL, pathEdges_cons_cons _ _ _ (p', s) rfl]
      have hne1 : (p, s) ∉ insert (p', s) (pathEdges rest) := by
        rw [Finset.mem_insert]; push Not
        refine ⟨fun h => hp'p (congrArg Prod.fst h).symm, fun h => hpnot (c8 _ h).1⟩
      have hne2 : (p', s) ∉ pathEdges rest := fun h => hsnot (c8 _ h).2
      rw [hW]
      refine ⟨?_, ?_, ?_, by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- nodup
        refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨hsnot, c1⟩⟩
        simp only [List.mem_cons, reduceCtorEq, false_or]
        exact hpnot
      · intro q hq
        simp only [List.mem_cons, Sum.inl.injEq, reduceCtorEq, false_or] at hq
        rcases hq with h | h
        · subst h; exact ⟨hpT, Relation.ReflTransGen.refl⟩
        · obtain ⟨h1, h2⟩ := c2 q h
          exact ⟨fun h' => h1 (Finset.mem_insert_of_mem h'), h2.tail hback⟩
      · intro s' hs'
        simp only [List.mem_cons, Sum.inr.injEq, reduceCtorEq, false_or] at hs'
        rcases hs' with h | h
        · subst h; exact ⟨p, hps, hpT⟩
        · obtain ⟨q, hq, hqT⟩ := c3 s' h
          exact ⟨q, hq, fun h' => hqT (Finset.mem_insert_of_mem h')⟩
      · refine ⟨se, ?_, g2, g3, ?_, q0, ?_, g6, ?_⟩
        · rw [hrL] at g1 ⊢; simpa using g1
        · intro v hv
          simp only [List.mem_cons] at hv
          rcases hv with h | h | h
          · left; exact h
          · right; right; subst h; exact sat_inr.mpr ⟨p', hp's⟩
          · rcases g4 v h with h' | h' | h'
            · right; right; subst h'; exact sat_inl.mpr ⟨s, hp's⟩
            · right; left; exact h'
            · right; right; exact h'
        · obtain ⟨b, L', hbL⟩ : ∃ b L', L = b :: L' := by
            cases L with
            | nil => rw [hrL] at c5; simp at c5
            | cons b L' => exact ⟨b, L', rfl⟩
          rw [hrL, hbL, lastEdge_cons3, lastEdge_cons3, ← hbL, ← hrL]; exact g5
        · simp [g7]
      · rw [hpe]
        intro e he
        rw [Finset.mem_insert, Finset.mem_insert] at he
        rcases he with h | h | h
        · subst h; simp [hps, hpsM]
        · subst h; simp [hp's, hp'sMs]
        · exact c6 h
      · intro A hA
        rw [hrL]
        refine List.IsChain.cons_cons ⟨hA _ (by simp), hA _ (by simp), hpsM⟩ ?_
        refine List.IsChain.cons_cons ⟨hA _ (by simp), hA _ (by simp [hrL]), hp's⟩ ?_
        rw [← hrL]
        exact c7 A (fun v hv => hA v (by simp [hv]))
      · rw [hpe]
        intro e he
        rw [Finset.mem_insert, Finset.mem_insert] at he
        rcases he with h | h | h
        · subst h; simp
        · subst h; simp [hrL]
        · obtain ⟨h1, h2⟩ := c8 e h; simp [h1, h2]
      · intro f v hv
        rw [hpe, Finset.sum_insert hne1, Finset.sum_insert hne2]
        have hn := term_nonneg f (pathEdges rest)
        simp only [List.mem_cons] at hv
        rcases hv with h | h | h
        · subst h; simp only [sub_self, abs_zero]; positivity
        · subst h
          have := abs_nonneg (f (Sum.inl p') - f (Sum.inr s))
          simp only
          linarith
        · have h1 := c9 f v h
          have h2 : |f (Sum.inl p) - f v| ≤ |f (Sum.inl p) - f (Sum.inr s)| +
              |f (Sum.inr s) - f (Sum.inl p')| + |f (Sum.inl p') - f v| := by
            have := abs_sub_le (f (Sum.inl p)) (f (Sum.inr s)) (f v)
            have := abs_sub_le (f (Sum.inr s)) (f (Sum.inl p')) (f v)
            linarith
          rw [abs_sub_comm (f (Sum.inr s)) (f (Sum.inl p'))] at h2
          simp only
          linarith
      · intro q hq
        simp only [List.mem_cons, Sum.inl.injEq, reduceCtorEq, false_or] at hq
        rcases hq with h | h
        · subst h; exact hp
        · exact c10a q h
      · intro s' hs'
        simp only [List.mem_cons, Sum.inr.injEq, reduceCtorEq, false_or] at hs'
        rcases hs' with h | h
        · subst h; exact hsS
        · exact c10b s' h
      · rintro v hv ⟨a, b⟩ he hinc
        rw [hpe]
        simp only [List.mem_cons] at hv
        rcases hv with rfl | rfl | h
        · simp at hinc; subst hinc
          rcases Finset.mem_union.mp he with he | he
          · right; exact ⟨(Finset.mem_sdiff.mp he).1, rfl⟩
          · left
            rw [fst_uniq hMs _ (Finset.mem_sdiff.mp he).1 _ hps rfl]
            exact Finset.mem_insert_self _ _
        · simp at hinc; subst hinc
          left
          rcases Finset.mem_union.mp he with he | he
          · rw [snd_uniq hM _ (Finset.mem_sdiff.mp he).1 _ hp's rfl]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · rw [snd_uniq hMs _ (Finset.mem_sdiff.mp he).1 _ hps rfl]
            exact Finset.mem_insert_self _ _
        · rcases c11 v h (a, b) he hinc with h' | ⟨h1, h2⟩
          · left; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h')
          · left
            simp only at h2; subst h2
            rw [fst_uniq hM _ h1 _ hp's rfl]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

end WALKO

theorem solution {X : Type*} [MetricSpace X] (I : Input X)
    (γ : ℝ) (hγ : 1 < γ) (tie : TieRule) (Mstar : Matching)
    (hMstar : IsOptimal I Mstar) (t : ℝ) (ht : 0 ≤ t) (r : ℕ)
    (hr : r ∈ freeAt I γ tie t) :
    SymmetricDifferencePath I.items (stateAt I γ tie t).off Mstar r
      (optimalPath I γ tie Mstar t r) := by
  have hst := BipartiteVRM.Competitive.Proof.stable_facts I γ hγ tie t ht
  have hM := hst.2.2.1
  obtain ⟨hMs, hR, hS⟩ := hMstar.1
  have hr' : r ∈ I.requests ∧ ¬ saturated (stateAt I γ tie t).off (.inl r) := by
    unfold freeAt at hr
    simp only [Finset.mem_filter] at hr
    exact ⟨hr.1, hr.2.2⟩
  obtain ⟨c1, -, -, c4, c5, ⟨se, g1, -, g3, -⟩, c6, c7, -, -, c10a, c10b, c11⟩ :=
    WALKO.general I.requests I.servers _ Mstar hM hMs hR r hr'.2 (I.requests.card + 1) ∅ r
      (Finset.empty_subset _) hr'.1 (Finset.notMem_empty _)
      (by intro q hq hqr; simp at hq; exact absurd hq hqr) (by simp)
  have e : optimalPath I γ tie Mstar t r =
      optimalWalk (stateAt I γ tie t).off Mstar (I.requests.card + 1) r := rfl
  rw [e]
  refine ⟨⟨c1, c4, hr'.2, ⟨se, g1, g3⟩, c7 _ ?_, c5⟩, c6, ?_⟩
  · intro v hv
    cases v with
    | inl q => simp [Input.items]; exact c10a q hv
    | inr s => simp [Input.items]; exact c10b s hv
  · intro v hv e he hinc
    rcases c11 v hv e he hinc with h | ⟨h1, h2⟩
    · exact h
    · exfalso
      apply hr'.2
      rw [WALKO.sat_inl]
      exact ⟨e.2, by rw [← h2]; exact h1⟩
