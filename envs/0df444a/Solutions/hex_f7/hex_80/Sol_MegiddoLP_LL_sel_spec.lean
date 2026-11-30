-- Prove2me | solution 1 for MegiddoLP.LL.sel_spec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:06:47.182128+00:00
-- url     : https://prove2.me/submissions/a111e06e-39fc-440a-92ca-eb03340fd6d9

import Definitions.hex_21.hex_6e.Def_MegiddoLP_LL_Spec


namespace MegiddoLP.LL.Sel
open MegiddoLP.LL

theorem len_filter_lt_ge (l : List ℝ) (q : ℝ) :
    (l.filter (fun z => decide (z < q))).length + (l.filter (fun z => decide (q ≤ z))).length
      = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases h : a < q
    · have h' : ¬ q ≤ a := not_le.2 h
      simp [List.filter_cons, h, h']; omega
    · have h' : q ≤ a := not_lt.1 h
      simp [List.filter_cons, h, h']; omega

theorem len_filter_le_gt (l : List ℝ) (q : ℝ) :
    (l.filter (fun z => decide (z ≤ q))).length + (l.filter (fun z => decide (q < z))).length
      = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases h : a ≤ q
    · have h' : ¬ q < a := not_lt.2 h
      simp [List.filter_cons, h, h']; omega
    · have h' : q < a := not_le.1 h
      simp [List.filter_cons, h, h']; omega

theorem len_filter_mono (l : List ℝ) (p q : ℝ → Bool) (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    by_cases hp : p a = true
    · have hq : q a = true := h a (by simp) hp
      simp [List.filter_cons, hp, hq]; omega
    · by_cases hq : q a = true
      · simp [List.filter_cons, hp, hq]; omega
      · simp [List.filter_cons, hp, hq]; omega

theorem len_filter_three (l : List ℝ) (q : ℝ) (pr : ℝ → Bool) :
    (l.filter pr).length = ((l.filter (fun z => decide (z < q))).filter pr).length +
      ((l.filter (fun z => decide (z = q))).filter pr).length +
      ((l.filter (fun z => decide (q < z))).filter pr).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rcases lt_trichotomy a q with h | h | h
    · have h1 : ¬ a = q := ne_of_lt h
      have h2 : ¬ q < a := not_lt.2 h.le
      by_cases hp : pr a = true
      · simp [List.filter_cons, h, h1, h2, hp] at ih ⊢; omega
      · simp [List.filter_cons, h, h1, h2, hp] at ih ⊢; omega
    · subst h
      by_cases hp : pr a = true
      · simp [List.filter_cons, hp] at ih ⊢; omega
      · simp [List.filter_cons, hp] at ih ⊢; omega
    · have h1 : ¬ a = q := ne_of_gt h
      have h2 : ¬ a < q := not_lt.2 h.le
      by_cases hp : pr a = true
      · simp [List.filter_cons, h, h1, h2, hp] at ih ⊢; omega
      · simp [List.filter_cons, h, h1, h2, hp] at ih ⊢; omega

theorem exists_kth (l : List ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ l.length) :
    ∃ x, IsKth l k x := by
  classical
  have hl : l ≠ [] := by rintro rfl; simp at hk; omega
  have hne' : l.toFinset.Nonempty := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l hl
    exact ⟨a, by simpa using ha⟩
  set A := l.toFinset.filter (fun y => k ≤ (l.filter (fun z => decide (z ≤ y))).length) with hA
  have hAne : A.Nonempty := by
    refine ⟨l.toFinset.max' hne', ?_⟩
    rw [hA, Finset.mem_filter]
    refine ⟨Finset.max'_mem _ _, ?_⟩
    rw [List.filter_eq_self.2]
    · exact hk
    · intro z hz
      have := Finset.le_max' l.toFinset z (by simpa using hz)
      simpa using this
  set y := A.min' hAne with hy
  have hyA : y ∈ A := Finset.min'_mem _ _
  rw [hA, Finset.mem_filter] at hyA
  refine ⟨y, by simpa using hyA.1, ?_, hyA.2⟩
  by_contra hcon
  push Not at hcon
  have hpos : 0 < (l.filter (fun z => decide (z < y))).length := by omega
  obtain ⟨w, hw⟩ := List.exists_mem_of_length_pos hpos
  rw [List.mem_filter] at hw
  set B := l.toFinset.filter (fun z => z < y) with hB
  have hBne : B.Nonempty := ⟨w, by rw [hB, Finset.mem_filter]; exact ⟨by simpa using hw.1, by simpa using hw.2⟩⟩
  set y' := B.max' hBne with hy'
  have hy'B : y' ∈ B := Finset.max'_mem _ _
  rw [hB, Finset.mem_filter] at hy'B
  have heq : l.filter (fun z => decide (z ≤ y')) = l.filter (fun z => decide (z < y)) := by
    apply List.filter_congr
    intro z hz
    by_cases h1 : z < y
    · have : z ≤ y' := Finset.le_max' B z (by rw [hB, Finset.mem_filter]; exact ⟨by simpa using hz, h1⟩)
      simp [h1, this]
    · have : ¬ z ≤ y' := fun h2 => h1 (lt_of_le_of_lt h2 hy'B.2)
      simp [h1, this]
  have hy'A : y' ∈ A := by
    rw [hA, Finset.mem_filter]; exact ⟨hy'B.1, by rw [heq]; exact hcon⟩
  have := Finset.min'_le A y' hy'A
  rw [← hy] at this
  exact absurd hy'B.2 (not_lt.2 this)

theorem filter_filter_eq_of (l : List ℝ) (p pr : ℝ → Bool) (h : ∀ z, pr z = true → p z = true) :
    (l.filter p).filter pr = l.filter pr := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro z _
  by_cases hz : pr z = true
  · simp [hz, h z hz]
  · simp [hz]

theorem kth_of_lo (seg : List ℝ) (q p : ℝ) (k : ℕ)
    (h : IsKth (seg.filter (fun z => decide (z < q))) k p) : IsKth seg k p := by
  obtain ⟨hm, h1, h2⟩ := h
  rw [List.mem_filter] at hm
  have hpq : p < q := by simpa using hm.2
  refine ⟨hm.1, ?_, ?_⟩
  · rw [filter_filter_eq_of] at h1
    · exact h1
    · intro z hz; simp at hz ⊢; linarith
  · rw [filter_filter_eq_of] at h2
    · exact h2
    · intro z hz; simp at hz ⊢; linarith

theorem filter_all (l : List ℝ) (p : ℝ → Bool) (h : ∀ z ∈ l, p z = true) : l.filter p = l :=
  List.filter_eq_self.2 h

theorem kth_of_hi (seg : List ℝ) (q p : ℝ) (k : ℕ)
    (hk : (seg.filter (fun z => decide (z < q))).length +
      (seg.filter (fun z => decide (z = q))).length < k)
    (h : IsKth (seg.filter (fun z => decide (q < z)))
      (k - (seg.filter (fun z => decide (z < q))).length -
        (seg.filter (fun z => decide (z = q))).length) p) : IsKth seg k p := by
  obtain ⟨hm, h1, h2⟩ := h
  rw [List.mem_filter] at hm
  have hpq : q < p := by simpa using hm.2
  have e1 := len_filter_three seg q (fun z => decide (z < p))
  have e2 := len_filter_three seg q (fun z => decide (z ≤ p))
  have f1 := filter_all (seg.filter (fun z => decide (z < q))) (fun z => decide (z < p))
    (by intro z hz; rw [List.mem_filter] at hz; simp at hz ⊢; linarith)
  have f2 := filter_all (seg.filter (fun z => decide (z = q))) (fun z => decide (z < p))
    (by intro z hz; rw [List.mem_filter] at hz; simp at hz ⊢; linarith)
  have f3 := filter_all (seg.filter (fun z => decide (z < q))) (fun z => decide (z ≤ p))
    (by intro z hz; rw [List.mem_filter] at hz; simp at hz ⊢; linarith)
  have f4 := filter_all (seg.filter (fun z => decide (z = q))) (fun z => decide (z ≤ p))
    (by intro z hz; rw [List.mem_filter] at hz; simp at hz ⊢; linarith)
  rw [f1, f2] at e1
  rw [f3, f4] at e2
  refine ⟨hm.1, ?_, ?_⟩ <;> omega

theorem kth_of_eq (seg : List ℝ) (q : ℝ) (k : ℕ)
    (hk1 : (seg.filter (fun z => decide (z < q))).length < k)
    (hk2 : k ≤ (seg.filter (fun z => decide (z < q))).length +
      (seg.filter (fun z => decide (z = q))).length) : IsKth seg k q := by
  have hpos : 0 < (seg.filter (fun z => decide (z = q))).length := by omega
  obtain ⟨w, hw⟩ := List.exists_mem_of_length_pos hpos
  rw [List.mem_filter] at hw
  have hwq : w = q := by simpa using hw.2
  refine ⟨hwq ▸ hw.1, hk1, ?_⟩
  have e2 := len_filter_three seg q (fun z => decide (z ≤ q))
  have f3 := filter_all (seg.filter (fun z => decide (z < q))) (fun z => decide (z ≤ q))
    (by intro z hz; rw [List.mem_filter] at hz; simp at hz ⊢; linarith)
  have f4 := filter_all (seg.filter (fun z => decide (z = q))) (fun z => decide (z ≤ q))
    (by intro z hz; rw [List.mem_filter] at hz; simp at hz ⊢; linarith)
  rw [f3, f4] at e2
  omega

theorem len_three (seg : List ℝ) (q : ℝ) :
    (seg.filter (fun z => decide (z < q))).length + (seg.filter (fun z => decide (z = q))).length +
      (seg.filter (fun z => decide (q < z))).length = seg.length := by
  have := len_filter_three seg q (fun _ => true)
  simp only [List.filter_true] at this
  omega

theorem lo_lt_of_mem (seg : List ℝ) (q : ℝ) (hq : q ∈ seg) :
    (seg.filter (fun z => decide (z < q))).length < seg.length ∧
      (seg.filter (fun z => decide (q < z))).length < seg.length := by
  have h3 := len_three seg q
  have : 0 < (seg.filter (fun z => decide (z = q))).length :=
    List.length_pos_of_mem (a := q) (by simp [List.mem_filter, hq])
  omega

def IsMed5 (G : List ℝ) (y : ℝ) : Prop :=
  (G.filter (fun z => decide (z < y))).length ≤ 2 ∧ 3 ≤ (G.filter (fun z => decide (z ≤ y))).length

def MedsOf (seg M : List ℝ) : Prop :=
  ∃ gs : List (List ℝ), ∃ rest : List ℝ, seg = gs.flatten ++ rest ∧ (∀ G ∈ gs, G.length = 5) ∧
    rest.length < 5 ∧ List.Forall₂ IsMed5 gs M

theorem len_flatten5 (gs : List (List ℝ)) (h5 : ∀ G ∈ gs, G.length = 5) :
    gs.flatten.length = 5 * gs.length := by
  induction gs with
  | nil => simp
  | cons G t ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    rw [h5 G (by simp), ih (fun G' h => h5 G' (List.mem_cons_of_mem _ h))]; ring

theorem meds_ge (gs : List (List ℝ)) (M : List ℝ) (h5 : ∀ G ∈ gs, G.length = 5)
    (hf : List.Forall₂ IsMed5 gs M) (q : ℝ) :
    3 * (M.filter (fun y => decide (q ≤ y))).length ≤
      (gs.flatten.filter (fun z => decide (q ≤ z))).length := by
  induction hf with
  | nil => simp
  | @cons G m gs' M' hG _ ih =>
    have ih' := ih (fun G' h => h5 G' (List.mem_cons_of_mem _ h))
    have hG5 := h5 G (by simp)
    simp only [List.flatten_cons, List.filter_append, List.length_append, List.filter_cons]
    by_cases hqm : q ≤ m
    · have hc := len_filter_lt_ge G m
      have hmono := len_filter_mono G (fun z => decide (m ≤ z)) (fun z => decide (q ≤ z))
        (by intro x _ hx; simp at hx ⊢; linarith)
      have := hG.1
      simp only [hqm, decide_true, if_true, List.length_cons]; omega
    · simp only [hqm, decide_false, Bool.false_eq_true, if_false]; omega

theorem meds_le (gs : List (List ℝ)) (M : List ℝ) (h5 : ∀ G ∈ gs, G.length = 5)
    (hf : List.Forall₂ IsMed5 gs M) (q : ℝ) :
    3 * (M.filter (fun y => decide (y ≤ q))).length ≤
      (gs.flatten.filter (fun z => decide (z ≤ q))).length := by
  induction hf with
  | nil => simp
  | @cons G m gs' M' hG _ ih =>
    have ih' := ih (fun G' h => h5 G' (List.mem_cons_of_mem _ h))
    simp only [List.flatten_cons, List.filter_append, List.length_append, List.filter_cons]
    by_cases hqm : m ≤ q
    · have hmono := len_filter_mono G (fun z => decide (z ≤ m)) (fun z => decide (z ≤ q))
        (by intro x _ hx; simp at hx ⊢; linarith)
      have := hG.2
      simp only [hqm, decide_true, if_true, List.length_cons]; omega
    · simp only [hqm, decide_false, Bool.false_eq_true, if_false]; omega

theorem medsOf_len (seg M : List ℝ) (hM : MedsOf seg M) :
    5 * M.length ≤ seg.length ∧ seg.length < 5 * M.length + 5 := by
  obtain ⟨gs, rest, rfl, h5, hr, hf⟩ := hM
  have := len_flatten5 gs h5
  have := hf.length_eq
  simp only [List.length_append]; omega

theorem mom_bound (seg M : List ℝ) (hM : MedsOf seg M) (q : ℝ)
    (hq : IsKth M ((M.length + 1) / 2) q) :
    10 * (seg.filter (fun z => decide (z < q))).length ≤ 7 * seg.length + 12 ∧
    10 * (seg.filter (fun z => decide (q < z))).length ≤ 7 * seg.length + 12 := by
  have hlen := medsOf_len seg M hM
  obtain ⟨gs, rest, hseg, h5, hr, hf⟩ := hM
  have hge := meds_ge gs M h5 hf q
  have hle := meds_le gs M h5 hf q
  have c1 := len_filter_lt_ge seg q
  have c2 := len_filter_le_gt seg q
  have c3 := len_filter_lt_ge M q
  obtain ⟨_, hq1, hq2⟩ := hq
  have a1 : (gs.flatten.filter (fun z => decide (q ≤ z))).length ≤
      (seg.filter (fun z => decide (q ≤ z))).length := by
    rw [hseg, List.filter_append, List.length_append]; omega
  have a2 : (gs.flatten.filter (fun z => decide (z ≤ q))).length ≤
      (seg.filter (fun z => decide (z ≤ q))).length := by
    rw [hseg, List.filter_append, List.length_append]; omega
  constructor <;> omega

end MegiddoLP.LL.Sel


namespace MegiddoLP.LL.Sel
open MegiddoLP.LL

noncomputable def row1 (x : ℝ) : Row := mkRow [x]

@[simp] theorem row1_zero (x : ℝ) : row1 x 0 = x := by simp [row1, mkRow]

def rseq : List RS → RS
  | [] => .skip
  | a :: l => .seq a (rseq l)

@[simp] theorem rseq_nil_run (r : Row) (st : RSt) : (rseq []).run r st = st := rfl
@[simp] theorem rseq_cons_run (r : Row) (a : RS) (l : List RS) (st : RSt) :
    (rseq (a :: l)).run r st = (rseq l).run r (a.run r st) := rfl
@[simp] theorem rseq_nil_writes (s : ℕ) : (rseq []).writes s ↔ False := Iff.rfl
@[simp] theorem rseq_cons_writes (a : RS) (l : List RS) (s : ℕ) :
    (rseq (a :: l)).writes s ↔ a.writes s ∨ (rseq l).writes s := Iff.rfl
@[simp] theorem rseq_nil_wf (W V Y : ℕ) (Z : Option ℕ) : (rseq []).wf W V Y Z ↔ True := Iff.rfl
@[simp] theorem rseq_cons_wf (W V Y : ℕ) (Z : Option ℕ) (a : RS) (l : List RS) :
    (rseq (a :: l)).wf W V Y Z ↔ a.wf W V Y Z ∧ (rseq l).wf W V Y Z := Iff.rfl

theorem rs_frame (r : Row) : ∀ (body : RS) (st : RSt) (s : ℕ), ¬ body.writes s →
    (body.run r st).sc s = st.sc s ∧ (body.run r st).out s = st.out s
  | .skip, _, _, _ => ⟨rfl, rfl⟩
  | .seq a b, st, s, h => by
    have h1 := rs_frame r a st s (fun h' => h (Or.inl h'))
    have h2 := rs_frame r b (a.run r st) s (fun h' => h (Or.inr h'))
    simp only [RS.run]; exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
  | .set t e, st, s, h => by
    simp only [RS.writes] at h
    simp [RS.run, Function.update_of_ne h]
  | .ite e a b, st, s, h => by
    simp only [RS.run]; split_ifs
    · exact rs_frame r a st s (fun h' => h (Or.inl h'))
    · exact rs_frame r b st s (fun h' => h (Or.inr h'))
  | .emit L es, st, s, h => by
    simp only [RS.writes] at h
    simp [RS.run, Function.update_of_ne h]
  | .next a b, st, s, h => by
    simp only [RS.run]
    split
    · exact rs_frame r a _ s (fun h' => h (Or.inl h'))
    · exact rs_frame r b st s (fun h' => h (Or.inr h'))

theorem foldl_frame (body : RS) (s : ℕ) (hs : ¬ body.writes s) : ∀ (rows : List Row) (st : RSt),
    (rows.foldl (fun st r => body.run r st) st).sc s = st.sc s ∧
      (rows.foldl (fun st r => body.run r st) st).out s = st.out s
  | [], _ => ⟨rfl, rfl⟩
  | r :: rows, st => by
    simp only [List.foldl_cons]
    have h1 := foldl_frame body s hs rows (body.run r st)
    have h2 := rs_frame r body st s hs
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem os_frame {inp : ℤ → ℝ} {P : OS} {E E' : Env} {c : ℕ} (h : LExec inp P E E' c) :
    ∀ s, ¬ P.writes s → E'.sc s = E.sc s ∧ E'.ls s = E.ls s := by
  induction h with
  | skip => intro s _; exact ⟨rfl, rfl⟩
  | seq _ _ ih1 ih2 =>
    intro s hs
    have a := ih1 s (fun h => hs (Or.inl h))
    have b := ih2 s (fun h => hs (Or.inr h))
    exact ⟨b.1.trans a.1, b.2.trans a.2⟩
  | set =>
    intro s hs; simp only [OS.writes] at hs
    simp [Function.update_of_ne hs]
  | iteT _ _ ih => intro s hs; exact ih s (fun h => hs (Or.inl h))
  | iteF _ _ ih => intro s hs; exact ih s (fun h => hs (Or.inr h))
  | loopExit => intro s _; exact ⟨rfl, rfl⟩
  | loopStep _ _ _ ih1 ih2 =>
    intro s hs
    have a := ih1 s hs
    have b := ih2 s hs
    exact ⟨b.1.trans a.1, b.2.trans a.2⟩
  | clear =>
    intro s hs; simp only [OS.writes] at hs
    simp [Function.update_of_ne hs]
  | scan =>
    intro s hs
    exact foldl_frame _ s hs _ _
  | scanLast =>
    intro s hs
    exact foldl_frame _ s hs _ _
  | dropLast =>
    intro s hs; simp only [OS.writes] at hs
    simp [Function.update_of_ne hs]
  | loadLP =>
    intro s hs; simp only [OS.writes] at hs
    simp [Function.update_of_ne hs]

inductive Iter (inp : ℤ → ℝ) (e : Ex) (body : OS) : Env → Env → ℕ → Prop
  | refl (E : Env) : Iter inp e body E E 0
  | step {E E1 E2 : Env} {c1 c2 : ℕ} : ¬ e.evalO E.sc ≤ 0 → LExec inp body E E1 c1 →
      Iter inp e body E1 E2 c2 → Iter inp e body E E2 (c1 + 1 + c2)

theorem Iter.trans {inp : ℤ → ℝ} {e : Ex} {body : OS} {E1 E2 E3 : Env} {c d : ℕ}
    (h1 : Iter inp e body E1 E2 c) (h2 : Iter inp e body E2 E3 d) :
    Iter inp e body E1 E3 (c + d) := by
  induction h1 with
  | refl => simpa using h2
  | step hc hb _ ih =>
    have := Iter.step hc hb (ih h2)
    rwa [show ∀ a b c : ℕ, a + 1 + (b + c) = a + 1 + b + c from fun a b c => by omega] at this

theorem Iter.loop {inp : ℤ → ℝ} {e : Ex} {body : OS} {E E' : Env} {c : ℕ}
    (h : Iter inp e body E E' c) (hx : e.evalO E'.sc ≤ 0) :
    LExec inp (.loop e body) E E' (c + 1) := by
  induction h with
  | refl => exact LExec.loopExit hx
  | step hc hb _ ih =>
    have := LExec.loopStep hc hb (ih hx)
    rwa [show ∀ a b : ℕ, a + (b + 1) + 1 = a + 1 + b + 1 from fun a b => by omega] at this

theorem Iter.single {inp : ℤ → ℝ} {e : Ex} {body : OS} {E E' : Env} {c : ℕ}
    (hc : ¬ e.evalO E.sc ≤ 0) (hb : LExec inp body E E' c) : Iter inp e body E E' (c + 1) := by
  simpa using Iter.step hc hb (Iter.refl E')

theorem foldl_inv {α β : Type} (f : β → α → β) (I : List α → β → Prop)
    (h : ∀ done x st, I done st → I (done ++ [x]) (f st x)) :
    ∀ (xs done : List α) (st : β), I done st → I (done ++ xs) (xs.foldl f st)
  | [], done, st, hI => by simpa using hI
  | x :: xs, done, st, hI => by
    have := foldl_inv f I h xs (done ++ [x]) (f st x) (h done x st hI)
    simpa using this

theorem scanEnv_none (E : Env) (body : RS) (rows : List Row) :
    scanEnv E none body rows =
      ⟨(rows.foldl (fun st r => body.run r st) ⟨E.sc, E.ls, [], fun _ => 0⟩).sc,
        (rows.foldl (fun st r => body.run r st) ⟨E.sc, E.ls, [], fun _ => 0⟩).out⟩ := rfl

theorem foldl_emit (L : ℕ) (es : List Ex) : ∀ (rows : List Row) (st : RSt),
    rows.foldl (fun st r => (RS.emit L es).run r st) st =
      ⟨st.sc, Function.update st.out L
          (st.out L ++ rows.map (fun r => mkRow (es.map (Ex.eval st.sc r st.r2)))), st.cur, st.r2⟩
  | [], st => by simp
  | r :: rows, st => by
    simp only [List.foldl_cons]
    rw [foldl_emit L es rows]
    simp [RS.run, Function.update_idem]

theorem scan_emit (E : Env) (L : ℕ) (es : List Ex) (rows : List Row) :
    scanEnv E none (.emit L es) rows =
      ⟨E.sc, Function.update E.ls L
        (E.ls L ++ rows.map (fun r => mkRow (es.map (Ex.eval E.sc r (fun _ => 0)))))⟩ := by
  rw [scanEnv_none, foldl_emit]

theorem copy_rows (sc : ℕ → ℝ) (xs : List ℝ) :
    (xs.map row1).map (fun r => mkRow ([Ex.col 0].map (Ex.eval sc r (fun _ => 0)))) =
      xs.map row1 := by
  simp [Ex.eval, row1, mkRow]

theorem drop_seg (pre : List Row) (xs : List ℝ) :
    (pre ++ xs.map row1).drop ((pre ++ xs.map row1).length - xs.length) = xs.map row1 := by
  apply List.drop_left'; simp

theorem take_seg (pre : List Row) (xs : List ℝ) :
    (pre ++ xs.map row1).take ((pre ++ xs.map row1).length - xs.length) = pre := by
  apply List.take_left'; simp

theorem drop_one (pre : List Row) (x : Row) :
    (pre ++ [x]).drop ((pre ++ [x]).length - 1) = [x] := by
  apply List.drop_left'; simp

theorem take_one (pre : List Row) (x : Row) :
    (pre ++ [x]).take ((pre ++ [x]).length - 1) = pre := by
  apply List.take_left'; simp

end MegiddoLP.LL.Sel


namespace MegiddoLP.LL.Sel
open MegiddoLP.LL

noncomputable def pB (b : ℕ) : RS :=
  .ite (.sub (.col 0) (.v (b+7)))
    (.ite (.sub (.v (b+7)) (.col 0)) (.set (b+11) (.add (.v (b+11)) (.c 1)))
      (.seq (.set (b+10) (.add (.v (b+10)) (.c 1))) (.emit (b+2) [.col 0])))
    (.seq (.set (b+12) (.add (.v (b+12)) (.c 1))) (.emit (b+3) [.col 0]))

noncomputable def PART (b : ℕ) : OS :=
  .seq (.clear (b+2)) (.seq (.clear (b+3)) (.seq (.set (b+10) (.c 0)) (.seq (.set (b+11) (.c 0))
    (.seq (.set (b+12) (.c 0)) (.scanLast b (b+8) none (pB b))))))

noncomputable def REPL (b L cv kv : ℕ) : OS :=
  .seq (.dropLast b (b+8)) (.seq (.scan L none (.emit b [.col 0])) (.seq (.dropLast (b+1) (b+13))
    (.seq (.scan (b+4) none (.emit (b+1) [.v cv, .v kv])) (.set (b+6) (.c 0)))))

noncomputable def ANS (b : ℕ) : OS :=
  .seq (.dropLast b (b+8)) (.seq (.dropLast (b+1) (b+13))
    (.seq (.set (b+5) (.sub (.v (b+5)) (.c 1))) (.set (b+6) (.c 1))))

noncomputable def DEC (b : ℕ) : OS :=
  .ite (.sub (.v (b+9)) (.v (b+10))) (REPL b (b+2) (b+10) (b+9))
    (.ite (.sub (.sub (.v (b+9)) (.v (b+10))) (.v (b+11))) (ANS b)
      (.seq (.set (b+26) (.sub (.sub (.v (b+9)) (.v (b+10))) (.v (b+11))))
        (REPL b (b+3) (b+12) (b+26))))

noncomputable def frow (f : List ℝ × ℕ) : Row := mkRow [(f.1.length : ℝ), (f.2 : ℝ)]

structure EncB (b : ℕ) (E : Env) (st : List (List ℝ × ℕ)) : Prop where
  S : E.ls b = (st.flatMap Prod.fst).map row1
  F : E.ls (b+1) = st.map frow
  dep : E.sc (b+5) = st.length
  one : E.sc (b+13) = 1
  O : (E.ls (b+4)).length = 1

theorem lx_dropLast (inp : ℤ → ℝ) (E : Env) (L m : ℕ) (pre : List Row) (xs : List ℝ)
    (hS : E.ls L = pre ++ xs.map row1) (hm : E.sc m = xs.length) :
    ∃ E', LExec inp (.dropLast L m) E E' (xs.length + 1) ∧ E'.sc = E.sc ∧ E'.ls L = pre ∧
      ∀ s, s ≠ L → E'.ls s = E.ls s := by
  have h := LExec.dropLast (inp := inp) (L := L) (E := E) xs.length hm (by simp [hS])
  rw [hS, take_seg] at h
  exact ⟨_, h, rfl, by simp, fun s hs => by simp [Function.update_of_ne hs]⟩

theorem lx_dropOne (inp : ℤ → ℝ) (E : Env) (L m : ℕ) (pre : List Row) (x : Row)
    (hS : E.ls L = pre ++ [x]) (hm : E.sc m = 1) :
    ∃ E', LExec inp (.dropLast L m) E E' 2 ∧ E'.sc = E.sc ∧ E'.ls L = pre ∧
      ∀ s, s ≠ L → E'.ls s = E.ls s := by
  have h := LExec.dropLast (inp := inp) (L := L) (E := E) 1 (by simpa using hm) (by simp [hS])
  rw [hS, take_one] at h
  exact ⟨_, h, rfl, by simp, fun s hs => by simp [Function.update_of_ne hs]⟩

theorem lx_copy (inp : ℤ → ℝ) (E : Env) (L S : ℕ) (xs : List ℝ) (hL : E.ls L = xs.map row1) :
    ∃ E', LExec inp (.scan L none (.emit S [.col 0])) E E' (xs.length + 1) ∧ E'.sc = E.sc ∧
      E'.ls S = E.ls S ++ xs.map row1 ∧ ∀ s, s ≠ S → E'.ls s = E.ls s := by
  have h := LExec.scan (inp := inp) (Y := L) (Z := none) (body := .emit S [.col 0]) (E := E)
  rw [scan_emit, hL, copy_rows] at h
  have h' : LExec inp (.scan L none (.emit S [.col 0])) E
      ⟨E.sc, Function.update E.ls S (E.ls S ++ xs.map row1)⟩ (xs.length + 1) := by simpa using h
  exact ⟨_, h', rfl, by simp, fun s hs => by simp [Function.update_of_ne hs]⟩

theorem lx_push (inp : ℤ → ℝ) (E : Env) (O F a c : ℕ) (r : Row) (hO : E.ls O = [r]) :
    ∃ E', LExec inp (.scan O none (.emit F [.v a, .v c])) E E' 2 ∧ E'.sc = E.sc ∧
      E'.ls F = E.ls F ++ [mkRow [E.sc a, E.sc c]] ∧ ∀ s, s ≠ F → E'.ls s = E.ls s := by
  have h := LExec.scan (inp := inp) (Y := O) (Z := none) (body := .emit F [.v a, .v c]) (E := E)
  rw [scan_emit, hO] at h
  have h' : LExec inp (.scan O none (.emit F [.v a, .v c])) E
      ⟨E.sc, Function.update E.ls F (E.ls F ++ [mkRow [E.sc a, E.sc c]])⟩ 2 := by
    simpa [Ex.eval] using h
  exact ⟨_, h', rfl, by simp, fun s hs => by simp [Function.update_of_ne hs]⟩

theorem pB_step (b : ℕ) (q x : ℝ) (st : RSt) (done : List ℝ)
    (h7 : st.sc (b+7) = q)
    (h10 : st.sc (b+10) = (done.filter (fun z => decide (z < q))).length)
    (h11 : st.sc (b+11) = (done.filter (fun z => decide (z = q))).length)
    (h12 : st.sc (b+12) = (done.filter (fun z => decide (q < z))).length)
    (h2 : st.out (b+2) = (done.filter (fun z => decide (z < q))).map row1)
    (h3 : st.out (b+3) = (done.filter (fun z => decide (q < z))).map row1) :
    let st' := (pB b).run (row1 x) st
    st'.sc (b+7) = q ∧
    st'.sc (b+10) = ((done ++ [x]).filter (fun z => decide (z < q))).length ∧
    st'.sc (b+11) = ((done ++ [x]).filter (fun z => decide (z = q))).length ∧
    st'.sc (b+12) = ((done ++ [x]).filter (fun z => decide (q < z))).length ∧
    st'.out (b+2) = ((done ++ [x]).filter (fun z => decide (z < q))).map row1 ∧
    st'.out (b+3) = ((done ++ [x]).filter (fun z => decide (q < z))).map row1 := by
  intro st'
  rcases lt_trichotomy x q with hx | hx | hx
  · have a1 : x - q ≤ 0 := by linarith
    have a2 : ¬ q - x ≤ 0 := by intro h; linarith
    have a3 : ¬ x = q := ne_of_lt hx
    have a4 : ¬ q < x := not_lt.2 hx.le
    simp [st', pB, RS.run, Ex.eval, a1, a2, a3, a4, hx, h7, h10, h11, h12, h2, h3,
      Function.update_apply, List.filter_append, row1, mkRow]
  · subst hx
    have a1 : x - x ≤ 0 := by simp
    simp [st', pB, RS.run, Ex.eval, a1, h7, h10, h11, h12, h2, h3,
      Function.update_apply, List.filter_append, row1, mkRow]
  · have a1 : ¬ x - q ≤ 0 := by intro h; linarith
    have a3 : ¬ x = q := ne_of_gt hx
    have a4 : ¬ x < q := not_lt.2 hx.le
    simp [st', pB, RS.run, Ex.eval, a1, a3, a4, hx, h7, h10, h11, h12, h2, h3,
      Function.update_apply, List.filter_append, row1, mkRow]

theorem part_spec (inp : ℤ → ℝ) (b : ℕ) (E : Env) (pre : List Row) (seg : List ℝ) (q : ℝ)
    (hS : E.ls b = pre ++ seg.map row1) (hm : E.sc (b+8) = seg.length) (hq : E.sc (b+7) = q) :
    ∃ E', LExec inp (PART b) E E' (seg.length + 6) ∧
      E'.sc (b+10) = (seg.filter (fun z => decide (z < q))).length ∧
      E'.sc (b+11) = (seg.filter (fun z => decide (z = q))).length ∧
      E'.sc (b+12) = (seg.filter (fun z => decide (q < z))).length ∧
      E'.ls (b+2) = (seg.filter (fun z => decide (z < q))).map row1 ∧
      E'.ls (b+3) = (seg.filter (fun z => decide (q < z))).map row1 := by
  set E5 : Env := ⟨Function.update (Function.update (Function.update E.sc (b+10) 0) (b+11) 0) (b+12) 0,
    Function.update (Function.update E.ls (b+2) []) (b+3) []⟩ with hE5
  have hS5 : E5.ls b = pre ++ seg.map row1 := by simp [hE5, hS]
  have hm5 : E5.sc (b+8) = seg.length := by simp [hE5, hm]
  have hsc := LExec.scanLast (inp := inp) (Y := b) (m := b+8) (Z := none) (body := pB b) (E := E5)
    seg.length hm5 (by simp [hS5])
  rw [hS5, drop_seg] at hsc
  have h5 : LExec inp (PART b) E (scanEnv E5 none (pB b) (seg.map row1)) (1 + (1 + (1 + (1 + (1 +
      (seg.length + 1)))))) := by
    refine LExec.seq LExec.clear (LExec.seq LExec.clear (LExec.seq LExec.set (LExec.seq LExec.set
      (LExec.seq LExec.set ?_))))
    simpa [hE5, Ex.evalO, Ex.eval] using hsc
  refine ⟨_, by convert h5 using 1; omega, ?_⟩
  rw [scanEnv_none, List.foldl_map]
  let I : List ℝ → RSt → Prop := fun done st =>
    st.sc (b+7) = q ∧
    st.sc (b+10) = (done.filter (fun z => decide (z < q))).length ∧
    st.sc (b+11) = (done.filter (fun z => decide (z = q))).length ∧
    st.sc (b+12) = (done.filter (fun z => decide (q < z))).length ∧
    st.out (b+2) = (done.filter (fun z => decide (z < q))).map row1 ∧
    st.out (b+3) = (done.filter (fun z => decide (q < z))).map row1
  have key := foldl_inv (fun st x => (pB b).run (row1 x) st) I
    (fun done x st h => pB_step b q x st done h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)
    seg [] ⟨E5.sc, E5.ls, [], fun _ => 0⟩ (by simp [I, hE5, hq])
  simp only [List.nil_append, I] at key
  exact ⟨key.2.1, key.2.2.1, key.2.2.2.1, key.2.2.2.2.1, key.2.2.2.2.2⟩

theorem repl_spec (inp : ℤ → ℝ) (b L cv kv : ℕ) (E : Env) (pre Fs : List Row) (seg new : List ℝ)
    (x r : Row) (k' : ℕ) (hLb : L ≠ b) (hL1 : L ≠ b+1)
    (hS : E.ls b = pre ++ seg.map row1) (hm : E.sc (b+8) = seg.length)
    (hF : E.ls (b+1) = Fs ++ [x]) (hone : E.sc (b+13) = 1) (hO : E.ls (b+4) = [r])
    (hN : E.ls L = new.map row1) (hcv : E.sc cv = new.length) (hkv : E.sc kv = k') :
    ∃ E' c, LExec inp (REPL b L cv kv) E E' c ∧ c ≤ seg.length + new.length + 7 ∧
      E'.sc = Function.update E.sc (b+6) 0 ∧ E'.ls b = pre ++ new.map row1 ∧
      E'.ls (b+1) = Fs ++ [mkRow [(new.length : ℝ), (k' : ℝ)]] ∧
      ∀ s, s ≠ b → s ≠ b+1 → E'.ls s = E.ls s := by
  obtain ⟨E1, h1, s1, l1, o1⟩ := lx_dropLast inp E b (b+8) pre seg hS hm
  obtain ⟨E2, h2, s2, l2, o2⟩ := lx_copy inp E1 L b new (by rw [o1 L hLb, hN])
  obtain ⟨E3, h3, s3, l3, o3⟩ := lx_dropOne inp E2 (b+1) (b+13) Fs x
    (by rw [o2 _ (by omega), o1 _ (by omega), hF]) (by rw [s2, s1, hone])
  obtain ⟨E4, h4, s4, l4, o4⟩ := lx_push inp E3 (b+4) (b+1) cv kv r
    (by rw [o3 _ (by omega), o2 _ (by omega), o1 _ (by omega), hO])
  refine ⟨_, _, LExec.seq h1 (LExec.seq h2 (LExec.seq h3 (LExec.seq h4 LExec.set))), by omega,
    ?_, ?_, ?_, ?_⟩
  · simp [Ex.evalO, Ex.eval, s4, s3, s2, s1]
  · simp only; rw [o4 _ (by omega), o3 _ (by omega), l2, l1]
  · simp only; rw [l4, l3, s3, s2, s1, hcv, hkv]
  · intro s h0 h1'
    simp only; rw [o4 _ h1', o3 _ h1', o2 _ h0, o1 _ h0]

theorem ans_spec (inp : ℤ → ℝ) (b : ℕ) (E : Env) (pre Fs : List Row) (seg : List ℝ) (x : Row)
    (hS : E.ls b = pre ++ seg.map row1) (hm : E.sc (b+8) = seg.length)
    (hF : E.ls (b+1) = Fs ++ [x]) (hone : E.sc (b+13) = 1) :
    ∃ E' c, LExec inp (ANS b) E E' c ∧ c ≤ seg.length + 5 ∧
      E'.sc = Function.update (Function.update E.sc (b+5) (E.sc (b+5) - 1)) (b+6) 1 ∧
      E'.ls b = pre ∧ E'.ls (b+1) = Fs ∧ ∀ s, s ≠ b → s ≠ b+1 → E'.ls s = E.ls s := by
  obtain ⟨E1, h1, s1, l1, o1⟩ := lx_dropLast inp E b (b+8) pre seg hS hm
  obtain ⟨E2, h2, s2, l2, o2⟩ := lx_dropOne inp E1 (b+1) (b+13) Fs x
    (by rw [o1 _ (by omega), hF]) (by rw [s1, hone])
  refine ⟨_, _, LExec.seq h1 (LExec.seq h2 (LExec.seq LExec.set LExec.set)), by omega,
    ?_, ?_, ?_, ?_⟩
  · simp [Ex.evalO, Ex.eval, s2, s1]
  · simp only; rw [o2 _ (by omega), l1]
  · simp only; rw [l2]
  · intro s h0 h1'
    simp only; rw [o2 _ h1', o1 _ h0]

theorem part_writes (b s : ℕ) (h : (PART b).writes s) :
    s = b+2 ∨ s = b+3 ∨ s = b+10 ∨ s = b+11 ∨ s = b+12 := by
  simp [PART, OS.writes, pB, RS.writes] at h; omega

def PDOut (b : ℕ) (E' : Env) (R : List (List ℝ × ℕ)) (seg : List ℝ) (k : ℕ) (q : ℝ) : Prop :=
  (EncB b E' R ∧ E'.sc (b+6) = 1 ∧ IsKth seg k (E'.sc (b+7))) ∨
  (∃ seg' k', (seg' = seg.filter (fun z => decide (z < q)) ∨
      seg' = seg.filter (fun z => decide (q < z))) ∧
    1 ≤ k' ∧ k' ≤ seg'.length ∧ (∀ p, IsKth seg' k' p → IsKth seg k p) ∧
    EncB b E' (R ++ [(seg', k')]) ∧ E'.sc (b+6) = 0)

theorem pd_spec (inp : ℤ → ℝ) (b : ℕ) (E : Env) (R : List (List ℝ × ℕ)) (seg : List ℝ) (k : ℕ)
    (q : ℝ) (hE : EncB b E (R ++ [(seg, k)])) (hm : E.sc (b+8) = seg.length)
    (hk : E.sc (b+9) = k) (hq : E.sc (b+7) = q) (hk1 : 1 ≤ k) (hk2 : k ≤ seg.length) :
    ∃ E' c, LExec inp (.seq (PART b) (DEC b)) E E' c ∧ c ≤ 3 * seg.length + 20 ∧
      PDOut b E' R seg k q := by
  set pre : List Row := (R.flatMap Prod.fst).map row1 with hpre
  set Fs : List Row := R.map frow with hFs
  have hS : E.ls b = pre ++ seg.map row1 := by rw [hE.S]; simp [hpre]
  have hF : E.ls (b+1) = Fs ++ [frow (seg, k)] := by rw [hE.F]; simp [hFs]
  obtain ⟨r, hr⟩ := List.length_eq_one_iff.1 hE.O
  obtain ⟨EP, hP, p10, p11, p12, p2, p3⟩ := part_spec inp b E pre seg q hS hm hq
  have fr := os_frame hP
  have fsc : ∀ s, s < b+2 ∨ (b+3 < s ∧ s < b+10) ∨ b+12 < s → EP.sc s = E.sc s := by
    intro s h1
    refine (fr s (fun h => ?_)).1
    have := part_writes b s h; omega
  have fls : ∀ s, s < b+2 ∨ (b+3 < s ∧ s < b+10) ∨ b+12 < s → EP.ls s = E.ls s := by
    intro s h1
    refine (fr s (fun h => ?_)).2
    have := part_writes b s h; omega
  have eS : EP.ls b = pre ++ seg.map row1 := by rw [fls b (by omega), hS]
  have eF : EP.ls (b+1) = Fs ++ [frow (seg, k)] := by rw [fls _ (by omega), hF]
  have eO : EP.ls (b+4) = [r] := by rw [fls _ (by omega), hr]
  have em : EP.sc (b+8) = seg.length := by rw [fsc _ (by omega), hm]
  have ek : EP.sc (b+9) = k := by rw [fsc _ (by omega), hk]
  have eq7 : EP.sc (b+7) = q := by rw [fsc _ (by omega), hq]
  have e5 : EP.sc (b+5) = ((R ++ [(seg, k)]).length : ℝ) := by
    rw [fsc _ (by omega), hE.dep]
  have e13 : EP.sc (b+13) = 1 := by rw [fsc _ (by omega), hE.one]
  have h3 := len_three seg q
  set lo := seg.filter (fun z => decide (z < q)) with hlo
  set eqs := seg.filter (fun z => decide (z = q)) with heqs
  set hi := seg.filter (fun z => decide (q < z)) with hhi
  by_cases cA : (k : ℝ) - (lo.length : ℝ) ≤ 0
  ·
    have hkl : k ≤ lo.length := by exact_mod_cast (show (k : ℝ) ≤ lo.length by linarith)
    obtain ⟨E', c', hR, hc', s', l0, l1, lo'⟩ := repl_spec inp b (b+2) (b+10) (b+9) EP pre Fs seg
      lo (frow (seg, k)) r k (by omega) (by omega) eS em eF e13 eO p2 p10 ek
    refine ⟨E', _, LExec.seq hP (LExec.iteT (by simpa [Ex.evalO, Ex.eval, ek, p10] using cA) hR),
      by omega, Or.inr ⟨lo, k, Or.inl rfl, hk1, hkl, fun p hp => kth_of_lo seg q p k hp,
        ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩⟩
    · rw [l0]; simp [hpre]
    · rw [l1]; simp [hFs, frow]
    · rw [s', Function.update_of_ne (by omega), e5]; simp
    · rw [s', Function.update_of_ne (by omega), e13]
    · rw [lo' _ (by omega) (by omega), eO]; rfl
    · rw [s']; simp
  · have hkl : lo.length < k := by
      exact_mod_cast (show (lo.length : ℝ) < k by linarith [not_le.1 cA])
    by_cases cB : (k : ℝ) - (lo.length : ℝ) - (eqs.length : ℝ) ≤ 0
    · have hke : k ≤ lo.length + eqs.length := by
        exact_mod_cast (show (k : ℝ) ≤ lo.length + eqs.length by linarith)
      obtain ⟨E', c', hA, hc', s', l0, l1, lo'⟩ := ans_spec inp b EP pre Fs seg (frow (seg, k))
        eS em eF e13
      refine ⟨E', _, LExec.seq hP (LExec.iteF (by simpa [Ex.evalO, Ex.eval, ek, p10] using cA)
        (LExec.iteT (by simpa [Ex.evalO, Ex.eval, ek, p10, p11] using cB) hA)),
        by omega, Or.inl ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩⟩
      · rw [l0]
      · rw [l1]
      · rw [s', Function.update_of_ne (by omega), Function.update_self, e5]; simp
      · rw [s', Function.update_of_ne (by omega), Function.update_of_ne (by omega), e13]
      · rw [lo' _ (by omega) (by omega), eO]; rfl
      · rw [s']; simp
      · rw [s', Function.update_of_ne (by omega), Function.update_of_ne (by omega), eq7]
        exact kth_of_eq seg q k hkl hke
    · have hke : lo.length + eqs.length < k := by
        exact_mod_cast (show (lo.length : ℝ) + eqs.length < k by linarith [not_le.1 cB])
      set E6 : Env := ⟨Function.update EP.sc (b+26) (EP.sc (b+9) - EP.sc (b+10) - EP.sc (b+11)),
        EP.ls⟩ with hE6
      have hcast : ((k - lo.length - eqs.length : ℕ) : ℝ) = (k : ℝ) - lo.length - eqs.length := by
        rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
      obtain ⟨E', c', hR, hc', s', l0, l1, lo'⟩ := repl_spec inp b (b+3) (b+12) (b+26) E6 pre Fs seg
        hi (frow (seg, k)) r (k - lo.length - eqs.length) (by omega) (by omega)
        (by simpa [hE6] using eS) (by simpa [hE6] using em) (by simpa [hE6] using eF)
        (by simpa [hE6] using e13) (by simpa [hE6] using eO) (by simpa [hE6] using p3)
        (by simpa [hE6] using p12) (by simp [hE6, ek, p10, p11, hcast])
      refine ⟨E', _, LExec.seq hP (LExec.iteF (by simpa [Ex.evalO, Ex.eval, ek, p10] using cA)
        (LExec.iteF (by simpa [Ex.evalO, Ex.eval, ek, p10, p11] using cB)
          (LExec.seq LExec.set hR))),
        by omega, Or.inr ⟨hi, k - lo.length - eqs.length, Or.inr rfl, by omega, by omega,
          fun p hp => kth_of_hi seg q p k hke hp, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩⟩
      · rw [l0]; simp [hpre]
      · rw [l1]; simp [hFs, frow]
      · rw [s', Function.update_of_ne (by omega)]; simp [hE6, e5]
      · rw [s', Function.update_of_ne (by omega)]; simp [hE6, e13]
      · rw [lo' _ (by omega) (by omega)]; simp [hE6, eO]
      · rw [s']; simp

end MegiddoLP.LL.Sel


namespace MegiddoLP.LL.Sel
open MegiddoLP.LL

theorem rseq_writes_iff (l : List RS) (s : ℕ) : (rseq l).writes s ↔ ∃ a ∈ l, a.writes s := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

theorem rseq_append_run (r : Row) (l1 l2 : List RS) (st : RSt) :
    (rseq (l1 ++ l2)).run r st = (rseq l2).run r ((rseq l1).run r st) := by
  induction l1 generalizing st with
  | nil => rfl
  | cons a t ih => simp [ih]

noncomputable def cs (b i j : ℕ) : RS :=
  .seq (.ite (.sub (.v (b+15+i)) (.v (b+15+j))) .skip (.set (b+20) (.add (.v (b+20)) (.c 1))))
    (.ite (.sub (.v (b+15+j)) (.v (b+15+i))) (.set (b+21) (.add (.v (b+21)) (.c 1))) .skip)

noncomputable def medStep (b i : ℕ) : RS :=
  rseq ([.set (b+20) (.c 0), .set (b+21) (.c 0)] ++ (List.range 5).map (cs b i) ++
    [.ite (.sub (.v (b+20)) (.c 2)) (.ite (.sub (.c 3) (.v (b+21))) (.set (b+22) (.v (b+15+i))) .skip)
      .skip])

noncomputable def MED5 (b : ℕ) : RS := rseq ((List.range 5).map (medStep b))

theorem cs_writes (b i j s : ℕ) (h : (cs b i j).writes s) : s = b+20 ∨ s = b+21 := by
  simp [cs, RS.writes] at h; omega

theorem medStep_writes (b i s : ℕ) (h : (medStep b i).writes s) :
    s = b+20 ∨ s = b+21 ∨ s = b+22 := by
  simp only [medStep, rseq_writes_iff, List.mem_append, List.mem_map, List.mem_cons,
    List.mem_range] at h
  obtain ⟨a, ha, hw⟩ := h
  rcases ha with (ha | ha) | ha
  · rcases ha with rfl | rfl | ha
    · simp [RS.writes] at hw; omega
    · simp [RS.writes] at hw; omega
    · simp at ha
  · obtain ⟨j, _, rfl⟩ := ha
    have := cs_writes b i j s hw; omega
  · rcases ha with rfl | ha
    · simp [RS.writes] at hw; omega
    · simp at ha

theorem MED5_writes (b s : ℕ) (h : (MED5 b).writes s) : s = b+20 ∨ s = b+21 ∨ s = b+22 := by
  simp only [MED5, rseq_writes_iff, List.mem_map, List.mem_range] at h
  obtain ⟨a, ⟨i, _, rfl⟩, hw⟩ := h
  exact medStep_writes b i s hw

theorem cs_run (b i j : ℕ) (r : Row) (st : RSt) (hi : i < 5) (hj : j < 5) :
    ((cs b i j).run r st).sc (b+20) =
      st.sc (b+20) + (if st.sc (b+15+j) < st.sc (b+15+i) then 1 else 0) ∧
    ((cs b i j).run r st).sc (b+21) =
      st.sc (b+21) + (if st.sc (b+15+j) ≤ st.sc (b+15+i) then 1 else 0) := by
  have n1 : b + 15 + i ≠ b + 20 := by omega
  have n2 : b + 15 + j ≠ b + 20 := by omega
  by_cases h1 : st.sc (b+15+i) - st.sc (b+15+j) ≤ 0
  · have a1 : ¬ st.sc (b+15+j) < st.sc (b+15+i) := by intro h; linarith
    by_cases h2 : st.sc (b+15+j) - st.sc (b+15+i) ≤ 0
    · have a2 : st.sc (b+15+j) ≤ st.sc (b+15+i) := by linarith
      simp [cs, RS.run, Ex.eval, h1, h2, a1, a2, Function.update_apply, n1, n2]
    · have a2 : ¬ st.sc (b+15+j) ≤ st.sc (b+15+i) := by intro h; linarith
      simp [cs, RS.run, Ex.eval, h1, h2, a1, a2, Function.update_apply, n1, n2]
  · have a1 : st.sc (b+15+j) < st.sc (b+15+i) := by linarith [not_le.1 h1]
    have h2 : st.sc (b+15+j) - st.sc (b+15+i) ≤ 0 := by linarith
    have a2 : st.sc (b+15+j) ≤ st.sc (b+15+i) := by linarith
    simp [cs, RS.run, Ex.eval, h1, h2, a1, a2, Function.update_apply, n1, n2]

theorem cnt_run (b i : ℕ) (r : Row) (hi : i < 5) : ∀ (js : List ℕ) (st : RSt), (∀ j ∈ js, j < 5) →
    ((rseq (js.map (cs b i))).run r st).sc (b+20) = st.sc (b+20) +
      ((js.map (fun j => st.sc (b+15+j))).filter (fun z => decide (z < st.sc (b+15+i)))).length ∧
    ((rseq (js.map (cs b i))).run r st).sc (b+21) = st.sc (b+21) +
      ((js.map (fun j => st.sc (b+15+j))).filter (fun z => decide (z ≤ st.sc (b+15+i)))).length ∧
    ∀ j < 5, ((rseq (js.map (cs b i))).run r st).sc (b+15+j) = st.sc (b+15+j)
  | [], st, _ => by simp
  | j :: js, st, hjs => by
    have hj : j < 5 := hjs j (by simp)
    set st1 := (cs b i j).run r st with hst1
    have fx : ∀ j' < 5, st1.sc (b+15+j') = st.sc (b+15+j') := fun j' hj' =>
      (rs_frame r (cs b i j) st _ (fun h => by have := cs_writes b i j _ h; omega)).1
    have ih := cnt_run b i r hi js st1 (fun j' h => hjs j' (by simp [h]))
    have c1 := cs_run b i j r st hi hj
    rw [← hst1] at c1
    simp only [List.map_cons, rseq_cons_run, ← hst1]
    refine ⟨?_, ?_, ?_⟩
    · rw [ih.1, c1.1, fx i hi]
      have : (js.map (fun j' => st1.sc (b+15+j'))) = js.map (fun j' => st.sc (b+15+j')) :=
        List.map_congr_left (fun j' h => fx j' (hjs j' (by simp [h])))
      rw [this]
      by_cases hc : st.sc (b+15+j) < st.sc (b+15+i) <;> simp [List.filter_cons, hc] <;> ring
    · rw [ih.2.1, c1.2, fx i hi]
      have : (js.map (fun j' => st1.sc (b+15+j'))) = js.map (fun j' => st.sc (b+15+j')) :=
        List.map_congr_left (fun j' h => fx j' (hjs j' (by simp [h])))
      rw [this]
      by_cases hc : st.sc (b+15+j) ≤ st.sc (b+15+i) <;> simp [List.filter_cons, hc] <;> ring
    · intro j' hj'; rw [ih.2.2 j' hj', fx j' hj']

open Classical in

def gl (sc : ℕ → ℝ) (b : ℕ) : List ℝ := (List.range 5).map (fun j => sc (b+15+j))

open Classical in
theorem medStep_run (b i : ℕ) (r : Row) (st : RSt) (hi : i < 5) :
    ((medStep b i).run r st).sc (b+22) =
      (if IsMed5 (gl st.sc b) (st.sc (b+15+i)) then st.sc (b+15+i) else st.sc (b+22)) ∧
    ∀ j < 5, ((medStep b i).run r st).sc (b+15+j) = st.sc (b+15+j) := by
  set st0 : RSt := (rseq [.set (b+20) (.c 0), .set (b+21) (.c 0)]).run r st with hst0
  have e20 : st0.sc (b+20) = 0 := by simp [hst0, RS.run, Ex.eval, Function.update_apply]
  have e21 : st0.sc (b+21) = 0 := by simp [hst0, RS.run, Ex.eval, Function.update_apply]
  have ex : ∀ j < 5, st0.sc (b+15+j) = st.sc (b+15+j) := by
    intro j hj
    have n1 : b + 15 + j ≠ b + 20 := by omega
    have n2 : b + 15 + j ≠ b + 21 := by omega
    simp [hst0, RS.run, Function.update_apply, n1, n2]
  have e22 : st0.sc (b+22) = st.sc (b+22) := by simp [hst0, RS.run, Function.update_apply]
  set st1 := (rseq ((List.range 5).map (cs b i))).run r st0 with hst1
  have c := cnt_run b i r hi (List.range 5) st0 (fun j h => by simpa using h)
  rw [← hst1] at c
  have hg : (List.range 5).map (fun j => st0.sc (b+15+j)) = gl st.sc b :=
    List.map_congr_left (fun j h => ex j (by simpa using h))
  rw [hg, e20, e21, ex i hi, zero_add] at c
  have e22' : st1.sc (b+22) = st.sc (b+22) := by
    rw [← e22]
    exact (rs_frame r _ st0 _ (fun h => by
      rw [rseq_writes_iff] at h
      obtain ⟨a, ha, hw⟩ := h
      simp only [List.mem_map, List.mem_range] at ha
      obtain ⟨j, _, rfl⟩ := ha
      have := cs_writes b i j _ hw; omega)).1
  have run_eq : (medStep b i).run r st = RS.run r (.ite (.sub (.v (b+20)) (.c 2))
      (.ite (.sub (.c 3) (.v (b+21))) (.set (b+22) (.v (b+15+i))) .skip) .skip) st1 := by
    simp only [medStep, rseq_append_run]
    rfl
  rw [run_eq]
  have n1 : b + 15 + i ≠ b + 22 := by omega
  refine ⟨?_, ?_⟩
  · by_cases hm : IsMed5 (gl st.sc b) (st.sc (b+15+i))
    · have a1 : st1.sc (b+20) - 2 ≤ 0 := by
        have := hm.1
        have h' : ((((gl st.sc b).filter (fun z => decide (z < st.sc (b+15+i)))).length : ℕ) : ℝ)
            ≤ 2 := by exact_mod_cast this
        rw [c.1]; linarith
      have a2 : 3 - st1.sc (b+21) ≤ 0 := by
        have := hm.2
        have h' : (3 : ℝ) ≤ ((((gl st.sc b).filter
            (fun z => decide (z ≤ st.sc (b+15+i)))).length : ℕ) : ℝ) := by exact_mod_cast this
        rw [c.2.1]; linarith
      simp [RS.run, Ex.eval, a1, a2, hm, c.2.2 i hi, ex i hi]
    · rw [if_neg hm]
      by_cases a1 : st1.sc (b+20) - 2 ≤ 0
      · have a2 : ¬ 3 - st1.sc (b+21) ≤ 0 := by
          intro a2; apply hm
          rw [c.1] at a1; rw [c.2.1] at a2
          constructor
          · have : ((((gl st.sc b).filter (fun z => decide (z < st.sc (b+15+i)))).length : ℕ) : ℝ)
                ≤ 2 := by linarith
            exact_mod_cast this
          · have : (3 : ℝ) ≤ ((((gl st.sc b).filter
                (fun z => decide (z ≤ st.sc (b+15+i)))).length : ℕ) : ℝ) := by linarith
            exact_mod_cast this
        simp [RS.run, Ex.eval, a1, a2, e22']
      · simp [RS.run, Ex.eval, a1, e22']
  · intro j hj
    have n2 : b + 15 + j ≠ b + 22 := by omega
    rw [← ex j hj, ← c.2.2 j hj]
    by_cases a1 : st1.sc (b+20) - 2 ≤ 0
    · by_cases a2 : 3 - st1.sc (b+21) ≤ 0
      · simp [RS.run, Ex.eval, a1, a2, Function.update_apply, n2]
      · simp [RS.run, Ex.eval, a1, a2]
    · simp [RS.run, Ex.eval, a1]

open Classical in
theorem med5_loop (b : ℕ) (r : Row) : ∀ (is : List ℕ) (st : RSt), (∀ i ∈ is, i < 5) →
    (IsMed5 (gl st.sc b) (st.sc (b+22)) ∨ ∃ i ∈ is, IsMed5 (gl st.sc b) (st.sc (b+15+i))) →
    IsMed5 (gl st.sc b) (((rseq (is.map (medStep b))).run r st).sc (b+22)) ∧
    ∀ j < 5, ((rseq (is.map (medStep b))).run r st).sc (b+15+j) = st.sc (b+15+j)
  | [], st, _, h => by
    refine ⟨?_, fun j _ => rfl⟩
    rcases h with h | ⟨i, hi, _⟩
    · simpa using h
    · simp at hi
  | i :: is, st, his, h => by
    have hi : i < 5 := his i (by simp)
    have ms := medStep_run b i r st hi
    set st1 := (medStep b i).run r st with hst1
    have hg : gl st1.sc b = gl st.sc b :=
      List.map_congr_left (fun j h => ms.2 j (by simpa using h))
    have ih := med5_loop b r is st1 (fun j h => his j (by simp [h]))
    simp only [List.map_cons, rseq_cons_run, ← hst1]
    rw [hg] at ih
    suffices hyp : IsMed5 (gl st.sc b) (st1.sc (b+22)) ∨
        ∃ i ∈ is, IsMed5 (gl st.sc b) (st1.sc (b+15+i)) by
      obtain ⟨ih1, ih2⟩ := ih hyp
      exact ⟨ih1, fun j hj => by rw [ih2 j hj, ms.2 j hj]⟩
    rw [ms.1]
    by_cases hm : IsMed5 (gl st.sc b) (st.sc (b+15+i))
    · left; rw [if_pos hm]; exact hm
    · rw [if_neg hm]
      rcases h with h | ⟨i', hi', hm'⟩
      · left; exact h
      · simp only [List.mem_cons] at hi'
        rcases hi' with rfl | hi'
        · exact absurd hm' hm
        · right; exact ⟨i', hi', by rw [ms.2 i' (his i' (by simp [hi']))]; exact hm'⟩

theorem exists_med5 (G : List ℝ) (hG : G.length = 5) : ∃ y ∈ G, IsMed5 G y := by
  obtain ⟨y, hy, h1, h2⟩ := exists_kth G 3 (by norm_num) (by omega)
  exact ⟨y, hy, by omega, h2⟩

theorem MED5_run (b : ℕ) (r : Row) (st : RSt) :
    IsMed5 (gl st.sc b) (((MED5 b).run r st).sc (b+22)) := by
  obtain ⟨y, hy, hm⟩ := exists_med5 (gl st.sc b) (by simp [gl])
  simp only [gl, List.mem_map, List.mem_range] at hy
  obtain ⟨i, hi, rfl⟩ := hy
  exact (med5_loop b r (List.range 5) st (fun j h => by simpa using h)
    (Or.inr ⟨i, by simpa using hi, hm⟩)).1

noncomputable def shL (b : ℕ) : List RS :=
  [.set (b+15) (.v (b+16)), .set (b+16) (.v (b+17)), .set (b+17) (.v (b+18)),
    .set (b+18) (.v (b+19)), .set (b+19) (.col 0), .set (b+14) (.add (.v (b+14)) (.c 1))]

noncomputable def FIN (b : ℕ) : RS :=
  rseq [MED5 b, .emit (b+2) [.v (b+22)], .set (b+14) (.c 0), .set (b+23) (.add (.v (b+23)) (.c 1)),
    .ite (.v (b+25)) (.seq (.set (b+25) (.c 1)) (.set (b+24) (.add (.v (b+24)) (.c 1))))
      (.set (b+25) (.c 0))]

noncomputable def MB (b : ℕ) : RS :=
  rseq (shL b ++ [.ite (.sub (.v (b+14)) (.c 4)) .skip (FIN b)])

theorem shL_run (b : ℕ) (x : ℝ) (st : RSt) :
    let st' := (rseq (shL b)).run (row1 x) st
    (∀ i < 4, st'.sc (b+15+i) = st.sc (b+16+i)) ∧ st'.sc (b+19) = x ∧
    st'.sc (b+14) = st.sc (b+14) + 1 ∧ (∀ s, s < b+14 ∨ b+19 < s → st'.sc s = st.sc s) ∧
    st'.out = st.out := by
  intro st'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    interval_cases i <;> simp [st', shL, RS.run, Ex.eval, Function.update_apply]
  · simp [st', shL, RS.run, Ex.eval, Function.update_apply, row1, mkRow]
  · simp [st', shL, RS.run, Ex.eval, Function.update_apply]
  · intro s hs
    have n1 : s ≠ b+14 := by omega
    have n2 : s ≠ b+15 := by omega
    have n3 : s ≠ b+16 := by omega
    have n4 : s ≠ b+17 := by omega
    have n5 : s ≠ b+18 := by omega
    have n6 : s ≠ b+19 := by omega
    simp [st', shL, RS.run, Function.update_apply, n1, n2, n3, n4, n5, n6]
  · simp [st', shL, RS.run]

theorem range_map_getD (G : List ℝ) : (List.range G.length).map (fun j => G.getD j 0) = G := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

def MI (b : ℕ) (done : List ℝ) (st : RSt) : Prop :=
  ∃ gs : List (List ℝ), ∃ l M : List ℝ, done = gs.flatten ++ l ∧ (∀ G ∈ gs, G.length = 5) ∧
    List.Forall₂ IsMed5 gs M ∧ l.length ≤ 4 ∧ st.sc (b+14) = l.length ∧
    (∀ i < l.length, st.sc (b+15+(5-l.length+i)) = l.getD i 0) ∧
    st.out (b+2) = M.map row1 ∧ st.sc (b+23) = M.length ∧
    st.sc (b+24) = ((M.length + 1) / 2 : ℕ) ∧ st.sc (b+25) = (M.length % 2 : ℕ)

theorem MB_step (b : ℕ) (done : List ℝ) (x : ℝ) (st : RSt) (h : MI b done st) :
    MI b (done ++ [x]) ((MB b).run (row1 x) st) := by
  obtain ⟨gs, l, M, hd, h5, hf, hl4, hcnt, hbuf, hT, hg, hh, ht⟩ := h
  obtain ⟨s1, s2, s3, s4, s5⟩ := shL_run b x st
  set stS := (rseq (shL b)).run (row1 x) st with hstS
  have hrun : (MB b).run (row1 x) st = RS.run (row1 x)
      (.ite (.sub (.v (b+14)) (.c 4)) .skip (FIN b)) stS := by
    simp only [MB, rseq_append_run]; rfl
  rw [hrun]
  rcases Nat.lt_or_ge l.length 4 with hl | hl
  · have c4 : stS.sc (b+14) - 4 ≤ 0 := by
      rw [s3, hcnt]; have : (l.length : ℝ) + 1 ≤ 4 := by exact_mod_cast hl
      linarith
    simp only [RS.run, Ex.eval, c4, if_true]
    refine ⟨gs, l ++ [x], M, by rw [hd]; simp, h5, hf, by simp; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [s3, hcnt]; simp
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi ⊢
      rcases Nat.lt_or_ge i l.length with hil | hil
      · have e1 := s1 (4 - l.length + i) (by omega)
        rw [show 5 - (l.length + 1) + i = 4 - l.length + i by omega, e1,
          show b + 16 + (4 - l.length + i) = b + 15 + (5 - l.length + i) by omega, hbuf i hil]
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hil]
      · have hi' : i = l.length := by omega
        subst hi'
        rw [show 5 - (l.length + 1) + l.length = 4 by omega, s2]
        simp [List.getD_eq_getElem?_getD]
    · rw [s5, hT]
    · rw [s4 _ (by omega), hg]
    · rw [s4 _ (by omega), hh]
    · rw [s4 _ (by omega), ht]
  · have hl' : l.length = 4 := by omega
    have c4 : ¬ stS.sc (b+14) - 4 ≤ 0 := by
      rw [s3, hcnt, hl']; norm_num
    simp only [RS.run, Ex.eval, c4, if_false]
    set G := l ++ [x] with hG
    have hG5 : G.length = 5 := by simp [hG, hl']
    have hbufS : ∀ i < 5, stS.sc (b+15+i) = G.getD i 0 := by
      intro i hi
      rcases Nat.lt_or_ge i 4 with hi4 | hi4
      · rw [s1 i hi4, show b + 16 + i = b + 15 + (5 - l.length + i) by omega, hbuf i (by omega)]
        simp [hG, List.getD_eq_getElem?_getD, List.getElem?_append_left (show i < l.length by omega)]
      · have : i = 4 := by omega
        subst this
        rw [s2]; simp [hG, List.getD_eq_getElem?_getD, hl']
    have hgl : gl stS.sc b = G := by
      have := range_map_getD G
      rw [hG5] at this
      rw [← this]
      exact List.map_congr_left (fun j h => hbufS j (by simpa using h))
    set st2 := (MED5 b).run (row1 x) stS with hst2
    have hmed := MED5_run b (row1 x) stS
    rw [← hst2, hgl] at hmed
    have f2 : ∀ s, s ≠ b+20 → s ≠ b+21 → s ≠ b+22 → st2.sc s = stS.sc s ∧ st2.out s = stS.out s :=
      fun s n1 n2 n3 => rs_frame _ _ _ _ (fun h => by have := MED5_writes b s h; omega)
    have e23 : st2.sc (b+23) = M.length := by
      rw [(f2 _ (by omega) (by omega) (by omega)).1, s4 _ (by omega), hg]
    have e24 : st2.sc (b+24) = ((M.length + 1) / 2 : ℕ) := by
      rw [(f2 _ (by omega) (by omega) (by omega)).1, s4 _ (by omega), hh]
    have e25 : st2.sc (b+25) = (M.length % 2 : ℕ) := by
      rw [(f2 _ (by omega) (by omega) (by omega)).1, s4 _ (by omega), ht]
    have eT : st2.out (b+2) = M.map row1 := by
      rw [(f2 _ (by omega) (by omega) (by omega)).2, s5, hT]
    simp only [FIN, rseq_cons_run, rseq_nil_run, ← hst2]
    refine ⟨gs ++ [G], [], M ++ [st2.sc (b+22)], ?_, ?_, ?_, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hd]; simp [hG]
    · intro G' hG'
      simp only [List.mem_append, List.mem_singleton] at hG'
      rcases hG' with hG' | rfl
      · exact h5 G' hG'
      · exact hG5
    · exact List.rel_append hf (List.Forall₂.cons hmed List.Forall₂.nil)
    · rcases Nat.mod_two_eq_zero_or_one M.length with hp | hp
      · have : ¬ (0 < st2.sc (b+25)) := by rw [e25, hp]; simp
        simp [RS.run, Ex.eval, e25, hp, Function.update_apply]
      · have : ¬ st2.sc (b+25) ≤ 0 := by rw [e25, hp]; norm_num
        simp [RS.run, Ex.eval, this, Function.update_apply]
    · simp
    · rcases Nat.mod_two_eq_zero_or_one M.length with hp | hp
      · simp [RS.run, Ex.eval, e25, hp, Function.update_apply, eT, row1]
      · have : ¬ st2.sc (b+25) ≤ 0 := by rw [e25, hp]; norm_num
        simp [RS.run, Ex.eval, this, Function.update_apply, eT, row1]
    · rcases Nat.mod_two_eq_zero_or_one M.length with hp | hp
      · simp [RS.run, Ex.eval, e25, hp, Function.update_apply, e23]
      · have : ¬ st2.sc (b+25) ≤ 0 := by rw [e25, hp]; norm_num
        simp [RS.run, Ex.eval, this, Function.update_apply, e23]
    · rcases Nat.mod_two_eq_zero_or_one M.length with hp | hp
      · have : (M.length + 1 + 1) / 2 = (M.length + 1) / 2 + 1 := by omega
        simp [RS.run, Ex.eval, e25, hp, Function.update_apply, e24, this]
      · have hne : ¬ st2.sc (b+25) ≤ 0 := by rw [e25, hp]; norm_num
        have : (M.length + 1 + 1) / 2 = (M.length + 1) / 2 := by omega
        simp [RS.run, Ex.eval, hne, Function.update_apply, e24, this]
    · rcases Nat.mod_two_eq_zero_or_one M.length with hp | hp
      · have : (M.length + 1) % 2 = 1 := by omega
        simp [RS.run, Ex.eval, e25, hp, Function.update_apply, this]
      · have hne : ¬ st2.sc (b+25) ≤ 0 := by rw [e25, hp]; norm_num
        have : (M.length + 1) % 2 = 0 := by omega
        simp [RS.run, Ex.eval, hne, Function.update_apply, this]

end MegiddoLP.LL.Sel


namespace MegiddoLP.LL.Sel
open MegiddoLP.LL

noncomputable def MEDS (b : ℕ) : OS :=
  .seq (.seq (.clear (b+2)) (.seq (.set (b+14) (.c 0)) (.seq (.set (b+23) (.c 0))
    (.seq (.set (b+24) (.c 0)) (.seq (.set (b+25) (.c 0)) (.scanLast b (b+8) none (MB b)))))))
      (.seq (.scan (b+2) none (.emit b [.col 0]))
        (.seq (.scan (b+4) none (.emit (b+1) [.v (b+23), .v (b+24)]))
          (.set (b+5) (.add (.v (b+5)) (.c 1)))))

noncomputable def READ (b : ℕ) : OS :=
  .scanLast (b+1) (b+13) none (rseq [.set (b+8) (.col 0), .set (b+9) (.col 1)])

noncomputable def PIV (b : ℕ) : OS := .scanLast b (b+13) none (.set (b+7) (.col 0))

noncomputable def BODY (b : ℕ) : OS :=
  .seq (READ b) (.ite (.v (b+6))
    (.ite (.sub (.v (b+8)) (.c 40)) (.seq (PIV b) (.seq (PART b) (DEC b))) (MEDS b))
    (.seq (PART b) (DEC b)))

theorem EncB.congr {b : ℕ} {E E' : Env} {st : List (List ℝ × ℕ)} (h : EncB b E st)
    (h0 : E'.ls b = E.ls b) (h1 : E'.ls (b+1) = E.ls (b+1)) (h4 : E'.ls (b+4) = E.ls (b+4))
    (h5 : E'.sc (b+5) = E.sc (b+5)) (h13 : E'.sc (b+13) = E.sc (b+13)) : EncB b E' st :=
  ⟨h0.trans h.S, h1.trans h.F, h5.trans h.dep, h13.trans h.one, by rw [h4]; exact h.O⟩

theorem MB_writes (b s : ℕ) (h : (MB b).writes s) : s = b+2 ∨ (b+14 ≤ s ∧ s ≤ b+25) := by
  by_cases hm : (MED5 b).writes s
  · have := MED5_writes b s hm; omega
  · simp [MB, FIN, shL, RS.writes, hm] at h; omega

theorem meds_spec (inp : ℤ → ℝ) (b : ℕ) (E : Env) (R : List (List ℝ × ℕ)) (seg : List ℝ) (k : ℕ)
    (hE : EncB b E (R ++ [(seg, k)])) (hm : E.sc (b+8) = seg.length) :
    ∃ E' c M, LExec inp (MEDS b) E E' c ∧ c ≤ 2 * seg.length + 15 ∧ MedsOf seg M ∧
      EncB b E' (R ++ [(seg, k), (M, (M.length + 1) / 2)]) ∧ E'.sc (b+6) = E.sc (b+6) := by
  set pre : List Row := (R.flatMap Prod.fst).map row1 with hpre
  have hS : E.ls b = pre ++ seg.map row1 := by rw [hE.S]; simp [hpre]
  obtain ⟨r, hr⟩ := List.length_eq_one_iff.1 hE.O
  set E5 : Env := ⟨Function.update (Function.update (Function.update (Function.update E.sc
    (b+14) 0) (b+23) 0) (b+24) 0) (b+25) 0, Function.update E.ls (b+2) []⟩ with hE5
  have hS5 : E5.ls b = pre ++ seg.map row1 := by simp [hE5, hS]
  have hm5 : E5.sc (b+8) = seg.length := by simp [hE5, hm]
  have hsc := LExec.scanLast (inp := inp) (Y := b) (m := b+8) (Z := none) (body := MB b) (E := E5)
    seg.length hm5 (by simp [hS5])
  rw [hS5, drop_seg] at hsc
  set EP := scanEnv E5 none (MB b) (seg.map row1) with hEP
  have h6 : LExec inp (.seq (.clear (b+2)) (.seq (.set (b+14) (.c 0)) (.seq (.set (b+23) (.c 0))
      (.seq (.set (b+24) (.c 0)) (.seq (.set (b+25) (.c 0)) (.scanLast b (b+8) none (MB b)))))))
      E EP (1 + (1 + (1 + (1 + (1 + (seg.length + 1)))))) := by
    refine LExec.seq LExec.clear (LExec.seq LExec.set (LExec.seq LExec.set (LExec.seq LExec.set
      (LExec.seq LExec.set ?_))))
    simpa [hE5, Ex.evalO, Ex.eval] using hsc
  have fr := os_frame hsc
  have fsc : ∀ s, s ≠ b+2 → s < b+14 ∨ b+25 < s → EP.sc s = E5.sc s ∧ EP.ls s = E5.ls s := by
    intro s h1 h2
    exact fr s (fun h => by have := MB_writes b s h; omega)

  have key := foldl_inv (fun st x => (MB b).run (row1 x) st) (MI b) (fun done x st h => MB_step b done x st h)
    seg [] ⟨E5.sc, E5.ls, [], fun _ => 0⟩
    ⟨[], [], [], by simp, by simp, List.Forall₂.nil, by simp, by simp [hE5], by simp,
      by simp [hE5], by simp [hE5], by simp [hE5], by simp [hE5]⟩
  simp only [List.nil_append] at key
  obtain ⟨gs, l, M, hd, h5, hf, hl4, -, -, hT, hg, hh, -⟩ := key
  have hMeds : MedsOf seg M := ⟨gs, l, hd, h5, by omega, hf⟩
  have hlen := medsOf_len seg M hMeds
  have eT : EP.ls (b+2) = M.map row1 := by
    rw [hEP, scanEnv_none, List.foldl_map]; exact hT
  have eg : EP.sc (b+23) = M.length := by
    rw [hEP, scanEnv_none, List.foldl_map]; exact hg
  have eh : EP.sc (b+24) = ((M.length + 1) / 2 : ℕ) := by
    rw [hEP, scanEnv_none, List.foldl_map]; exact hh
  obtain ⟨E7, h7, s7, l7, o7⟩ := lx_copy inp EP (b+2) b M eT
  obtain ⟨E8, h8, s8, l8, o8⟩ := lx_push inp E7 (b+4) (b+1) (b+23) (b+24) r
    (by rw [o7 _ (by omega), (fsc _ (by omega) (by omega)).2]; simp [hE5, hr])
  refine ⟨_, _, M, LExec.seq h6 (LExec.seq h7 (LExec.seq h8 LExec.set)), by omega, hMeds,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only
    rw [o8 _ (by omega), l7, (fsc _ (by omega) (by omega)).2, hS5]; simp [hpre]
  · simp only
    rw [l8, o7 _ (by omega), (fsc _ (by omega) (by omega)).2, s7, eg, eh]
    simp [hE5, hE.F, frow]
  · simp only [Ex.evalO, Ex.eval, Function.update_self]
    rw [s8, s7, (fsc _ (by omega) (by omega)).1]; simp [hE5, hE.dep]; ring
  · simp only [Ex.evalO, Ex.eval]
    rw [Function.update_of_ne (by omega), s8, s7, (fsc _ (by omega) (by omega)).1]
    simp [hE5, hE.one]
  · simp only
    rw [o8 _ (by omega), o7 _ (by omega), (fsc _ (by omega) (by omega)).2]; simp [hE5, hr]
  · simp only [Ex.evalO, Ex.eval]
    rw [Function.update_of_ne (by omega), s8, s7, (fsc _ (by omega) (by omega)).1]
    simp [hE5]

theorem read_spec (inp : ℤ → ℝ) (b : ℕ) (E : Env) (R : List (List ℝ × ℕ)) (seg : List ℝ) (k : ℕ)
    (hE : EncB b E (R ++ [(seg, k)])) :
    LExec inp (READ b) E ⟨Function.update (Function.update E.sc (b+8) seg.length) (b+9) k, E.ls⟩ 2 := by
  have hF : E.ls (b+1) = R.map frow ++ [frow (seg, k)] := by rw [hE.F]; simp
  have h := LExec.scanLast (inp := inp) (Y := b+1) (m := b+13) (Z := none)
    (body := rseq [.set (b+8) (.col 0), .set (b+9) (.col 1)]) (E := E) 1 (by rw [hE.one]; simp)
    (by simp [hF])
  rw [hF, drop_one] at h
  have n : b + 9 ≠ b + 8 := by omega
  unfold READ
  simpa [scanEnv_none, RS.run, Ex.eval, frow, mkRow, Function.update_apply] using h

theorem piv_spec (inp : ℤ → ℝ) (b : ℕ) (E : Env) (pre : List Row) (seg' : List ℝ) (q : ℝ)
    (hS : E.ls b = pre ++ (seg' ++ [q]).map row1) (hone : E.sc (b+13) = 1) :
    LExec inp (PIV b) E ⟨Function.update E.sc (b+7) q, E.ls⟩ 2 := by
  have hS' : E.ls b = (pre ++ seg'.map row1) ++ [row1 q] := by rw [hS]; simp
  have h := LExec.scanLast (inp := inp) (Y := b) (m := b+13) (Z := none)
    (body := .set (b+7) (.col 0)) (E := E) 1 (by rw [hone]; simp) (by simp [hS']; omega)
  rw [hS', drop_one] at h
  unfold PIV
  simpa [scanEnv_none, RS.run, Ex.eval] using h

theorem body_pend (inp : ℤ → ℝ) (b : ℕ) (E : Env) (R : List (List ℝ × ℕ)) (seg : List ℝ) (k : ℕ)
    (q : ℝ) (hE : EncB b E (R ++ [(seg, k)])) (hv : E.sc (b+6) = 1) (hq : E.sc (b+7) = q)
    (hk1 : 1 ≤ k) (hk2 : k ≤ seg.length) :
    ∃ E' c, LExec inp (BODY b) E E' c ∧ c ≤ 3 * seg.length + 30 ∧ PDOut b E' R seg k q := by
  have hR := read_spec inp b E R seg k hE
  set E1 : Env := ⟨Function.update (Function.update E.sc (b+8) seg.length) (b+9) k, E.ls⟩ with hE1
  have hE1' : EncB b E1 (R ++ [(seg, k)]) := hE.congr rfl rfl rfl (by simp [hE1]) (by simp [hE1])
  obtain ⟨E', c, hP, hc, hout⟩ := pd_spec inp b E1 R seg k q hE1' (by simp [hE1]) (by simp [hE1])
    (by simp [hE1, hq]) hk1 hk2
  have c6 : ¬ (Ex.v (b+6)).evalO E1.sc ≤ 0 := by simp [hE1, Ex.evalO, Ex.eval, hv]
  exact ⟨E', _, LExec.seq hR (LExec.iteF c6 hP), by omega, hout⟩

theorem body_small (inp : ℤ → ℝ) (b : ℕ) (E : Env) (R : List (List ℝ × ℕ)) (seg : List ℝ) (k : ℕ)
    (hE : EncB b E (R ++ [(seg, k)])) (hv : E.sc (b+6) = 0) (hs : seg.length ≤ 40)
    (hk1 : 1 ≤ k) (hk2 : k ≤ seg.length) :
    ∃ E' c q, q ∈ seg ∧ LExec inp (BODY b) E E' c ∧ c ≤ 3 * seg.length + 30 ∧
      PDOut b E' R seg k q := by
  have hR := read_spec inp b E R seg k hE
  set E1 : Env := ⟨Function.update (Function.update E.sc (b+8) seg.length) (b+9) k, E.ls⟩ with hE1
  have hE1' : EncB b E1 (R ++ [(seg, k)]) := hE.congr rfl rfl rfl (by simp [hE1]) (by simp [hE1])
  obtain ⟨seg', q, hseg⟩ : ∃ seg' q, seg = seg' ++ [q] := by
    rcases List.eq_nil_or_concat seg with h | ⟨L, x, h⟩
    · subst h; simp at hk2; omega
    · exact ⟨L, x, by rw [h, List.concat_eq_append]⟩
  have hS1 : E1.ls b = (R.flatMap Prod.fst).map row1 ++ (seg' ++ [q]).map row1 := by
    rw [hE1'.S, ← hseg]; simp
  have hPv := piv_spec inp b E1 _ seg' q hS1 hE1'.one
  set E2 : Env := ⟨Function.update E1.sc (b+7) q, E1.ls⟩ with hE2
  have hE2' : EncB b E2 (R ++ [(seg, k)]) := hE1'.congr rfl rfl rfl (by simp [hE2]) (by simp [hE2])
  obtain ⟨E', c, hP, hc, hout⟩ := pd_spec inp b E2 R seg k q hE2' (by simp [hE2, hE1])
    (by simp [hE2, hE1]) (by simp [hE2]) hk1 hk2
  have c6 : (Ex.v (b+6)).evalO E1.sc ≤ 0 := by simp [hE1, Ex.evalO, Ex.eval, hv]
  have c8 : (Ex.sub (.v (b+8)) (.c 40)).evalO E1.sc ≤ 0 := by
    simp [hE1, Ex.evalO, Ex.eval]; exact_mod_cast hs
  exact ⟨E', _, q, by simp [hseg], LExec.seq hR (LExec.iteT c6 (LExec.iteT c8
    (LExec.seq hPv hP))), by omega, hout⟩

theorem body_big (inp : ℤ → ℝ) (b : ℕ) (E : Env) (R : List (List ℝ × ℕ)) (seg : List ℝ) (k : ℕ)
    (hE : EncB b E (R ++ [(seg, k)])) (hv : E.sc (b+6) = 0) (hs : 40 < seg.length) :
    ∃ E' c M, LExec inp (BODY b) E E' c ∧ c ≤ 3 * seg.length + 30 ∧ MedsOf seg M ∧
      EncB b E' (R ++ [(seg, k), (M, (M.length + 1) / 2)]) ∧ E'.sc (b+6) = 0 := by
  have hR := read_spec inp b E R seg k hE
  set E1 : Env := ⟨Function.update (Function.update E.sc (b+8) seg.length) (b+9) k, E.ls⟩ with hE1
  have hE1' : EncB b E1 (R ++ [(seg, k)]) := hE.congr rfl rfl rfl (by simp [hE1]) (by simp [hE1])
  obtain ⟨E', c, M, hM, hc, hMeds, hEnc, h6⟩ := meds_spec inp b E1 R seg k hE1' (by simp [hE1])
  have c6 : (Ex.v (b+6)).evalO E1.sc ≤ 0 := by simp [hE1, Ex.evalO, Ex.eval, hv]
  have c8 : ¬ (Ex.sub (.v (b+8)) (.c 40)).evalO E1.sc ≤ 0 := by
    simp [hE1, Ex.evalO, Ex.eval]; exact_mod_cast hs
  refine ⟨E', _, M, LExec.seq hR (LExec.iteT c6 (LExec.iteF c8 hM)), by omega, hMeds, hEnc, ?_⟩
  rw [h6]; simp [hE1, hv]

end MegiddoLP.LL.Sel


namespace MegiddoLP.LL.Sel
open MegiddoLP.LL

def KeyP (inp : ℤ → ℝ) (b n : ℕ) : Prop :=
  ∀ (seg : List ℝ) (k : ℕ) (R : List (List ℝ × ℕ)) (E : Env), seg.length = n → 1 ≤ k → k ≤ n →
    EncB b E (R ++ [(seg, k)]) → E.sc (b+6) = 0 →
    ∃ E' c, Iter inp (.v (b+5)) (BODY b) E E' c ∧ c ≤ 200 * n ∧ EncB b E' R ∧
      E'.sc (b+6) = 1 ∧ IsKth seg k (E'.sc (b+7))

theorem after_pd (inp : ℤ → ℝ) (b n : ℕ) (ih : ∀ m < n, KeyP inp b m) (E1 : Env)
    (R : List (List ℝ × ℕ)) (seg : List ℝ) (k : ℕ) (q : ℝ) (c0 : ℕ)
    (hout : PDOut b E1 R seg k q)
    (hb : ∀ seg' : List ℝ, (seg' = seg.filter (fun z => decide (z < q)) ∨
      seg' = seg.filter (fun z => decide (q < z))) → seg'.length < n ∧ 200 * seg'.length + c0 ≤ 200 * n)
    (hc0 : c0 ≤ 200 * n) :
    ∃ E' c, Iter inp (.v (b+5)) (BODY b) E1 E' c ∧ c0 + c ≤ 200 * n ∧ EncB b E' R ∧
      E'.sc (b+6) = 1 ∧ IsKth seg k (E'.sc (b+7)) := by
  rcases hout with ⟨hE, h6, hk⟩ | ⟨seg', k', hs', hk1, hk2, htr, hE, h6⟩
  · exact ⟨E1, 0, Iter.refl E1, by omega, hE, h6, hk⟩
  · obtain ⟨hlt, hcost⟩ := hb seg' hs'
    obtain ⟨E', c, hI, hc, hE', h6', hk'⟩ := ih seg'.length hlt seg' k' R E1 rfl hk1 hk2 hE h6
    exact ⟨E', c, hI, by omega, hE', h6', htr _ hk'⟩

theorem cond_pos (b : ℕ) (E : Env) (R : List (List ℝ × ℕ)) (x : List ℝ × ℕ)
    (hE : EncB b E (R ++ [x])) : ¬ (Ex.v (b+5)).evalO E.sc ≤ 0 := by
  simp only [Ex.evalO, Ex.eval, hE.dep, List.length_append, List.length_singleton]
  push_cast
  intro h
  have : (0 : ℝ) ≤ R.length := by positivity
  linarith

theorem key (inp : ℤ → ℝ) (b : ℕ) : ∀ n, KeyP inp b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro seg k R E hn hk1 hk2 hE hv
  subst hn
  by_cases hs : seg.length ≤ 40
  · obtain ⟨E1, c1, q, hq, hB, hc1, hout⟩ := body_small inp b E R seg k hE hv hs hk1 hk2
    have hsz := lo_lt_of_mem seg q hq
    obtain ⟨E', c, hI, hc, hE', h6, hk⟩ := after_pd inp b seg.length ih E1 R seg k q (c1 + 1) hout
      (by
        intro seg' hs'
        rcases hs' with rfl | rfl <;> constructor <;> omega)
      (by omega)
    exact ⟨E', _, Iter.step (cond_pos b E R _ hE) hB hI, by omega, hE', h6, hk⟩
  · have hs' : 40 < seg.length := by omega
    obtain ⟨E1, c1, M, hB, hc1, hMeds, hE1, hv1⟩ := body_big inp b E R seg k hE hv hs'
    have hlen := medsOf_len seg M hMeds
    have hE1' : EncB b E1 ((R ++ [(seg, k)]) ++ [(M, (M.length + 1) / 2)]) := by
      simpa using hE1
    obtain ⟨E2, c2, hI2, hc2, hE2, hv2, hk2'⟩ := ih M.length (by omega) M ((M.length + 1) / 2)
      (R ++ [(seg, k)]) E1 rfl (by omega) (by omega) hE1' hv1
    obtain ⟨E3, c3, hB3, hc3, hout⟩ := body_pend inp b E2 R seg k (E2.sc (b+7)) hE2 hv2 rfl hk1 hk2
    have hmom := mom_bound seg M hMeds (E2.sc (b+7)) hk2'
    obtain ⟨E', c, hI, hc, hE', h6, hk⟩ := after_pd inp b seg.length ih E3 R seg k (E2.sc (b+7))
      (c1 + 1 + c2 + (c3 + 1)) hout
      (by
        intro seg' hs'
        rcases hs' with rfl | rfl <;> constructor <;> omega)
      (by omega)
    refine ⟨E', _, Iter.step (cond_pos b E R _ hE) hB
      (Iter.trans hI2 (Iter.step (cond_pos b E2 R _ hE2) hB3 hI)), by omega, hE', h6, hk⟩

noncomputable def INIT (b Y k : ℕ) : OS :=
  .seq (.clear b) (.seq (.clear (b+1)) (.seq (.clear (b+4)) (.seq (.set (b+27) (.c 0))
    (.seq (.scan Y none (rseq [.emit b [.col 0], .set (b+27) (.add (.v (b+27)) (.c 1))]))
      (.seq (.set (b+13) (.c 1)) (.seq (.scanLast Y (b+13) none (.emit (b+4) []))
        (.seq (.scan (b+4) none (.emit (b+1) [.v (b+27), .v k]))
          (.seq (.set (b+5) (.c 1)) (.set (b+6) (.c 0))))))))))

theorem init_spec (inp : ℤ → ℝ) (b Y k k0 : ℕ) (E : Env) (hY : Y < b) (hk : k < b)
    (hk0 : E.sc k = (k0 : ℝ)) (hne : 1 ≤ (E.ls Y).length) :
    ∃ E' c, LExec inp (INIT b Y k) E E' c ∧ c ≤ (E.ls Y).length + 15 ∧
      EncB b E' [((E.ls Y).map (fun row => row 0), k0)] ∧ E'.sc (b+6) = 0 := by
  set rows := E.ls Y with hrows
  set E3 : Env := ⟨Function.update E.sc (b+27) 0,
    Function.update (Function.update (Function.update E.ls b []) (b+1) []) (b+4) []⟩ with hE3
  have hY3 : E3.ls Y = rows := by simp [hE3, hrows]; rw [Function.update_of_ne (by omega),
    Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have h4 : LExec inp (.scan Y none (rseq [.emit b [.col 0], .set (b+27) (.add (.v (b+27)) (.c 1))]))
      E3 (scanEnv E3 none (rseq [.emit b [.col 0], .set (b+27) (.add (.v (b+27)) (.c 1))]) rows)
      (rows.length + 1) := by
    have := LExec.scan (inp := inp) (Y := Y) (Z := none)
      (body := rseq [.emit b [.col 0], .set (b+27) (.add (.v (b+27)) (.c 1))]) (E := E3)
    rwa [hY3] at this
  set E4 := scanEnv E3 none (rseq [.emit b [.col 0], .set (b+27) (.add (.v (b+27)) (.c 1))]) rows
    with hE4

  let I : List Row → RSt → Prop := fun done st =>
    st.out b = done.map (fun r => row1 (r 0)) ∧ st.sc (b+27) = done.length
  have key := foldl_inv (fun st r => (rseq [.emit b [.col 0],
      .set (b+27) (.add (.v (b+27)) (.c 1))]).run r st) I
    (by
      intro done x st h
      obtain ⟨h1, h2⟩ := h
      constructor
      · simp [RS.run, Ex.eval, h1, row1]
      · simp [RS.run, Ex.eval, h2, Function.update_apply])
    rows [] ⟨E3.sc, E3.ls, [], fun _ => 0⟩ (by simp [I, hE3])
  simp only [List.nil_append, I] at key
  have e4S : E4.ls b = rows.map (fun r => row1 (r 0)) := by rw [hE4, scanEnv_none]; exact key.1
  have e4n : E4.sc (b+27) = rows.length := by rw [hE4, scanEnv_none]; exact key.2
  have fr := os_frame h4
  have f4 : ∀ s, s ≠ b → s ≠ b+27 → E4.sc s = E3.sc s ∧ E4.ls s = E3.ls s := by
    intro s h1 h2
    exact fr s (by simp [OS.writes, RS.writes]; omega)
  have hb4 : E4.ls (b+4) = [] := by rw [(f4 _ (by omega) (by omega)).2]; simp [hE3]
  have hb1 : E4.ls (b+1) = [] := by rw [(f4 _ (by omega) (by omega)).2]; simp [hE3]
  have hk4 : E4.sc k = k0 := by
    rw [(f4 _ (by omega) (by omega)).1]; simp [hE3]; rw [Function.update_of_ne (by omega), hk0]
  have hY4 : E4.ls Y = rows := by rw [(f4 _ (by omega) (by omega)).2, hY3]
  set E5 : Env := ⟨Function.update E4.sc (b+13) 1, E4.ls⟩ with hE5
  obtain ⟨pre, rl, hrl⟩ : ∃ pre rl, rows = pre ++ [rl] := by
    rcases List.eq_nil_or_concat rows with h | ⟨L, x, h⟩
    · rw [h] at hne; simp at hne
    · exact ⟨L, x, by rw [h, List.concat_eq_append]⟩
  have h6 := LExec.scanLast (inp := inp) (Y := Y) (m := b+13) (Z := none)
    (body := .emit (b+4) []) (E := E5) 1 (by simp [hE5]) (by simp [hE5, hY4, hrl])
  rw [show E5.ls Y = pre ++ [rl] by simp [hE5, hY4, hrl], drop_one, scan_emit] at h6
  set E6 : Env := ⟨E5.sc, Function.update E5.ls (b+4) (E5.ls (b+4) ++
    [rl].map (fun r => mkRow (([] : List Ex).map (Ex.eval E5.sc r (fun _ => 0)))))⟩ with hE6
  obtain ⟨E7, h7, s7, l7, o7⟩ := lx_push inp E6 (b+4) (b+1) (b+27) k (mkRow [])
    (by simp [hE6, hE5, hb4])
  refine ⟨_, _, LExec.seq LExec.clear (LExec.seq LExec.clear (LExec.seq LExec.clear
    (LExec.seq LExec.set (LExec.seq h4 (LExec.seq LExec.set (LExec.seq h6
      (LExec.seq h7 (LExec.seq LExec.set LExec.set)))))))), by omega, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only
    rw [o7 _ (by omega)]; simp [hE6, hE5, e4S, hrows]
  · simp only
    rw [l7]
    simp [hE6, hE5, hb1, frow, e4n, hrows]
    rw [Function.update_of_ne (by omega), hk4]
  · simp [Ex.evalO, Ex.eval]
  · simp only [Ex.evalO, Ex.eval]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), s7]; simp [hE6, hE5]
  · simp only
    rw [o7 _ (by omega)]; simp [hE6, hE5, hb4]
  · simp [Ex.evalO, Ex.eval]

noncomputable def selP (b Y k r : ℕ) : OS :=
  .seq (INIT b Y k) (.seq (.loop (.v (b+5)) (BODY b)) (.set r (.v (b+7))))

noncomputable def sel (b Y k r : ℕ) : OS := if Y < b then selP b Y k r else .skip

theorem selP_wf (W V b Y k r : ℕ) (hW : 2 ≤ W) (hV : b + 28 ≤ V) (hY : Y < V) (hYb : Y < b) :
    (selP b Y k r).wf W V := by
  simp [selP, INIT, BODY, READ, PIV, PART, pB, DEC, REPL, ANS, MEDS, MB, shL, FIN, MED5, medStep, cs,
    OS.wf, RS.wf, Ex.noCol, Ex.colLt, List.range_succ]
  omega

theorem sel_wf (W V b Y k r : ℕ) (hW : 2 ≤ W) (hV : b + 28 ≤ V) (hY : Y < V) :
    (sel b Y k r).wf W V := by
  unfold sel
  split_ifs with h
  · exact selP_wf W V b Y k r hW hV hY h
  · trivial

theorem sel_writes (b Y k r s : ℕ) (h : (sel b Y k r).writes s) :
    (b ≤ s ∧ s < b + 28) ∨ s = r := by
  unfold sel at h
  split_ifs at h with hYb
  swap
  · exact absurd h id
  by_cases h1 : (MB b).writes s
  · have := MB_writes b s h1; omega
  by_cases h2 : (PART b).writes s
  · have := part_writes b s h2; omega
  simp [selP, INIT, BODY, READ, PIV, DEC, REPL, ANS, MEDS, OS.writes, RS.writes, h1, h2] at h
  omega

theorem sel_ok : SelOK sel 28 2 220 where
  wf := fun W V b Y k r hW hV hY => sel_wf W V b Y k r hW hV hY
  writes := sel_writes
  spec := by
    intro inp E b Y k r k0 hY hk hr hk0 hk1 hk2
    simp only [sel, if_pos hY]
    obtain ⟨E1, c1, hI, hc1, hE1, hv1⟩ := init_spec inp b Y k k0 E hY hk hk0 (by omega)
    obtain ⟨E2, c2, hL, hc2, hE2, -, hkth⟩ := key inp b ((E.ls Y).length)
      ((E.ls Y).map (fun row => row 0)) k0 [] E1 (by simp) hk1 hk2 (by simpa using hE1) hv1
    have hx : (Ex.v (b+5)).evalO E2.sc ≤ 0 := by simp [Ex.evalO, Ex.eval, hE2.dep]
    refine ⟨_, _, LExec.seq hI (LExec.seq (Iter.loop hL hx) LExec.set), by omega, ?_⟩
    simpa [Ex.evalO, Ex.eval] using hkth

theorem sel_spec' : ∃ (sel : ℕ → ℕ → ℕ → ℕ → OS) (sz w C : ℕ), SelOK sel sz w C :=
  ⟨sel, 28, 2, 220, sel_ok⟩

end MegiddoLP.LL.Sel


open MegiddoLP.LL in
theorem solution : ∃ (sel : ℕ → ℕ → ℕ → ℕ → OS) (sz w C : ℕ), SelOK sel sz w C :=
  MegiddoLP.LL.Sel.sel_spec'
