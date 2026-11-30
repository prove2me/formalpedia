-- Prove2me | solution 1 for InflMaxAdapt.Gladkov.dfs_exploration
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:22:14.02634+00:00
-- url     : https://prove2.me/submissions/a3e35f27-1ff8-4e25-9b62-003dc0f3e194

import Mathlib
import Definitions.hex_da.hex_1b.Def_InflMaxAdapt_FinBern
import Definitions.hex_02.hex_2e.Def_InflMaxAdapt_Conn

namespace InflMaxAdapt
namespace GladkovDFS

variable {V : Type}

theorem conn_mono {E F : Finset (Sym2 V)} (h : E ⊆ F) {u v : V} (hc : Conn E u v) : Conn F u v := by
  unfold Conn at *
  exact hc.mono (SimpleGraph.fromEdgeSet_mono (by exact_mod_cast h))

theorem conn_trans {E : Finset (Sym2 V)} {u v w : V} (h1 : Conn E u v) (h2 : Conn E v w) :
    Conn E u w := SimpleGraph.Reachable.trans h1 h2

theorem conn_symm {E : Finset (Sym2 V)} {u v : V} (h1 : Conn E u v) : Conn E v u :=
  SimpleGraph.Reachable.symm h1

theorem conn_refl (E : Finset (Sym2 V)) (u : V) : Conn E u u := SimpleGraph.Reachable.refl u

theorem conn_edge {E : Finset (Sym2 V)} {u v : V} (h : s(u, v) ∈ E) : Conn E u v := by
  by_cases huv : u = v
  · subst huv; exact conn_refl E u
  · unfold Conn
    exact SimpleGraph.Adj.reachable (by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨by exact_mod_cast h, huv⟩)

/-- `e` is an edge between consecutive entries of the list `l`. -/
def IsLE (l : List V) (e : Sym2 V) : Prop :=
  ∃ L1 x y L2, l = L1 ++ x :: y :: L2 ∧ e = s(x, y)

theorem isLE_cons_cons (x y : V) (l : List V) : IsLE (x :: y :: l) s(x, y) :=
  ⟨[], x, y, l, rfl, rfl⟩

theorem isLE_cons {l : List V} {e : Sym2 V} (x : V) (h : IsLE l e) : IsLE (x :: l) e := by
  obtain ⟨L1, u, v, L2, rfl, rfl⟩ := h
  exact ⟨x :: L1, u, v, L2, rfl, rfl⟩

theorem isLE_of_cons {w : V} {l : List V} {e : Sym2 V} (h : IsLE (w :: l) e) :
    (∃ x rest, l = x :: rest ∧ e = s(w, x)) ∨ IsLE l e := by
  obtain ⟨L1, u, v, L2, hl, rfl⟩ := h
  cases L1 with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    exact Or.inl ⟨v, L2, rfl, rfl⟩
  | cons z L1 =>
    simp only [List.cons_append, List.cons.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    exact Or.inr ⟨L1, u, v, L2, rfl, rfl⟩

theorem mem_of_isLE {l : List V} {e : Sym2 V} (h : IsLE l e) : ∀ u ∈ e, u ∈ l := by
  obtain ⟨L1, x, y, L2, rfl, rfl⟩ := h
  intro u hu
  rcases Sym2.mem_iff.1 hu with rfl | rfl <;> simp

theorem isLE_append_left {L1 L2 : List V} {e : Sym2 V} (h : IsLE L1 e) : IsLE (L1 ++ L2) e := by
  obtain ⟨M1, x, y, M2, rfl, rfl⟩ := h
  exact ⟨M1, x, y, M2 ++ L2, by simp, rfl⟩

theorem isLE_append_right {L1 L2 : List V} {e : Sym2 V} (h : IsLE L2 e) : IsLE (L1 ++ L2) e := by
  obtain ⟨M1, x, y, M2, rfl, rfl⟩ := h
  exact ⟨L1 ++ M1, x, y, M2, by simp, rfl⟩

/-- an edge of `L1 ++ [y]` has an endpoint in `L1`. -/
theorem isLE_concat {L1 : List V} {y : V} {e : Sym2 V} (h : IsLE (L1 ++ [y]) e) :
    ∃ u ∈ e, u ∈ L1 := by
  induction L1 with
  | nil =>
    obtain ⟨M1, x, z, M2, hl, rfl⟩ := h
    have := congrArg List.length hl
    simp at this
    omega
  | cons w L1 ih =>
    rcases isLE_of_cons (by simpa using h) with ⟨x, rest, hx, rfl⟩ | h'
    · exact ⟨w, Sym2.mem_mk_left _ _, by simp⟩
    · obtain ⟨u, hu, hu'⟩ := ih h'
      exact ⟨u, hu, by simp [hu']⟩

theorem conn_of_isLE {D : Finset (Sym2 V)} {l : List V} (h : ∀ e, IsLE l e → e ∈ D) :
    ∀ u ∈ l, ∀ v ∈ l, Conn D u v := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have ih' := ih (fun e he => h e (isLE_cons x he))
    have hx : ∀ v ∈ l, Conn D x v := by
      intro v hv
      cases l with
      | nil => simp at hv
      | cons y l' =>
        exact conn_trans (conn_edge (h _ (isLE_cons_cons x y l'))) (ih' y (by simp) v hv)
    intro u hu v hv
    simp only [List.mem_cons] at hu hv
    rcases hu with rfl | hu <;> rcases hv with rfl | hv
    · exact conn_refl _ _
    · exact hx v hv
    · exact conn_symm (hx u hu)
    · exact ih' u hu v hv

theorem isLE_split_disjoint {L1 L2 : List V} {y : V} (hnd : (L1 ++ y :: L2).Nodup) {e : Sym2 V}
    (h1 : IsLE (L1 ++ [y]) e) (h2 : IsLE (y :: L2) e) : False := by
  obtain ⟨u, hu, hu1⟩ := isLE_concat h1
  have hu2 := mem_of_isLE h2 u hu
  rw [List.nodup_append] at hnd
  exact hnd.2.2 u hu1 u hu2 rfl

/-- state of the lazy depth-first search -/
structure DSt (V : Type) where
  stk : List V
  fin : Finset V
  Q : Finset (Sym2 V)

variable [Fintype V] [DecidableEq V]
set_option linter.unusedSectionVars false

def DK (s : DSt V) : Finset V := s.stk.toFinset ∪ s.fin

noncomputable def dstep (b c : V) (C : Finset (Sym2 V)) (s : DSt V) : DSt V :=
  match s.stk with
  | [] => s
  | x :: rest =>
    if x = b ∨ x = c then s else
    if h : ∃ w, w ∉ DK s ∧ s(x, w) ∉ s.Q then
      if s(x, h.choose) ∈ C then ⟨h.choose :: s.stk, s.fin, insert s(x, h.choose) s.Q⟩
      else ⟨s.stk, s.fin, insert s(x, h.choose) s.Q⟩
    else ⟨rest, insert x s.fin, s.Q⟩

theorem dstep_cases (b c : V) (C : Finset (Sym2 V)) (s : DSt V) :
    (dstep b c C s = s ∧ (s.stk = [] ∨ ∃ x rest, s.stk = x :: rest ∧ (x = b ∨ x = c))) ∨
    (∃ x rest w, s.stk = x :: rest ∧ ¬ (x = b ∨ x = c) ∧ w ∉ DK s ∧ s(x, w) ∉ s.Q ∧
      ((s(x, w) ∈ C ∧ dstep b c C s = ⟨w :: s.stk, s.fin, insert s(x, w) s.Q⟩) ∨
       (s(x, w) ∉ C ∧ dstep b c C s = ⟨s.stk, s.fin, insert s(x, w) s.Q⟩))) ∨
    (∃ x rest, s.stk = x :: rest ∧ ¬ (x = b ∨ x = c) ∧ (∀ w, w ∉ DK s → s(x, w) ∈ s.Q) ∧
      dstep b c C s = ⟨rest, insert x s.fin, s.Q⟩) := by
  unfold dstep
  split
  · next h => exact Or.inl ⟨rfl, Or.inl h⟩
  · next x rest h =>
    split_ifs with h1 h2 h3
    · exact Or.inl ⟨rfl, Or.inr ⟨x, rest, h, h1⟩⟩
    · exact Or.inr (Or.inl ⟨x, rest, h2.choose, h, h1, h2.choose_spec.1, h2.choose_spec.2,
        Or.inl ⟨h3, rfl⟩⟩)
    · exact Or.inr (Or.inl ⟨x, rest, h2.choose, h, h1, h2.choose_spec.1, h2.choose_spec.2,
        Or.inr ⟨h3, rfl⟩⟩)
    · push Not at h2
      exact Or.inr (Or.inr ⟨x, rest, h, h1, h2, rfl⟩)

theorem dstep_Q (b c : V) (C C' : Finset (Sym2 V)) (s : DSt V) :
    (dstep b c C s).Q = (dstep b c C' s).Q := by
  unfold dstep
  split
  · rfl
  · split_ifs <;> rfl

theorem dstep_det (b c : V) (C C' : Finset (Sym2 V)) (s : DSt V)
    (h : ∀ e ∈ (dstep b c C s).Q, (e ∈ C ↔ e ∈ C')) : dstep b c C' s = dstep b c C s := by
  revert h
  unfold dstep
  split
  · intro; rfl
  · split_ifs with h1 h2 h3 h4 h4 <;> intro h
    all_goals first | rfl | (exfalso; have := h _ (Finset.mem_insert_self _ _); tauto)

noncomputable def drun (a b c : V) (C : Finset (Sym2 V)) : ℕ → DSt V
  | 0 => ⟨[a], ∅, ∅⟩
  | t + 1 => dstep b c C (drun a b c C t)

theorem dstep_Q_mono (b c : V) (C : Finset (Sym2 V)) (s : DSt V) : s.Q ⊆ (dstep b c C s).Q := by
  rcases dstep_cases b c C s with ⟨h, _⟩ | ⟨x, rest, w, -, -, -, -, ⟨-, h⟩ | ⟨-, h⟩⟩ | ⟨x, rest, -, -, -, h⟩ <;>
    rw [h] <;> simp [Finset.subset_insert]

theorem dstep_Q_card (b c : V) (C : Finset (Sym2 V)) (s : DSt V) :
    ((dstep b c C s).Q \ s.Q).card ≤ 1 := by
  rcases dstep_cases b c C s with ⟨h, _⟩ | ⟨x, rest, w, -, -, -, -, ⟨-, h⟩ | ⟨-, h⟩⟩ | ⟨x, rest, -, -, -, h⟩ <;>
    rw [h] <;> simp
  all_goals
    calc _ ≤ ({s(x, w)} : Finset (Sym2 V)).card := Finset.card_le_card (by
          intro e he; simp at he ⊢; tauto)
      _ = 1 := by simp

theorem drun_det (a b c : V) (C C' : Finset (Sym2 V)) :
    ∀ t, C ∩ (drun a b c C t).Q = C' ∩ (drun a b c C t).Q → drun a b c C' t = drun a b c C t := by
  intro t
  induction t with
  | zero => intro; rfl
  | succ t ih =>
    intro h
    have hmono := dstep_Q_mono b c C (drun a b c C t)
    have hagree : ∀ e ∈ (dstep b c C (drun a b c C t)).Q, (e ∈ C ↔ e ∈ C') := by
      intro e he
      have := congrArg (e ∈ ·) h
      simp only [Finset.mem_inter, eq_iff_iff] at this
      have he' : e ∈ (drun a b c C (t + 1)).Q := he
      simpa [he'] using this
    have h' : C ∩ (drun a b c C t).Q = C' ∩ (drun a b c C t).Q := by
      ext e
      constructor
      · intro he
        rw [Finset.mem_inter] at he ⊢
        exact ⟨(hagree e (hmono he.2)).1 he.1, he.2⟩
      · intro he
        rw [Finset.mem_inter] at he ⊢
        exact ⟨(hagree e (hmono he.2)).2 he.1, he.2⟩
    show dstep b c C' (drun a b c C' t) = dstep b c C (drun a b c C t)
    rw [ih h']
    exact dstep_det b c C C' _ hagree

structure Inv (a b c : V) (C : Finset (Sym2 V)) (s : DSt V) : Prop where
  last : s.stk = [] ∨ ∃ l, s.stk = l ++ [a]
  nodup : s.stk.Nodup
  disj : ∀ v ∈ s.stk, v ∉ s.fin
  openK : ∀ e ∈ s.Q, e ∈ C → ∀ v ∈ e, v ∈ DK s
  finQ : ∀ y ∈ s.fin, ∀ w, w ∉ DK s → s(y, w) ∈ s.Q
  path : ∀ e, IsLE s.stk e → e ∈ C ∧ e ∈ s.Q
  bfin : b ∉ s.fin
  cfin : c ∉ s.fin
  bhead : b ∈ s.stk → s.stk.head? = some b
  chead : c ∈ s.stk → s.stk.head? = some c
  aK : a ∈ DK s

theorem mem_DK {s : DSt V} {v : V} : v ∈ DK s ↔ v ∈ s.stk ∨ v ∈ s.fin := by
  simp [DK]

theorem inv_init (a b c : V) (C : Finset (Sym2 V)) (hab : a ≠ b) (hac : a ≠ c) :
    Inv a b c C ⟨[a], ∅, ∅⟩ where
  last := Or.inr ⟨[], rfl⟩
  nodup := List.nodup_singleton a
  disj := by simp
  openK := by simp
  finQ := by simp
  path := by
    intro e he
    obtain ⟨L1, x, y, L2, hl, -⟩ := he
    have := congrArg List.length hl
    simp at this
    omega
  bfin := by simp
  cfin := by simp
  bhead := by intro h; simp at h; exact absurd h.symm hab
  chead := by intro h; simp at h; exact absurd h.symm hac
  aK := by simp [DK]

theorem inv_step (a b c : V) (C : Finset (Sym2 V)) (s : DSt V) (hI : Inv a b c C s) :
    Inv a b c C (dstep b c C s) := by
  rcases dstep_cases b c C s with ⟨h, _⟩ | ⟨x, rest, w, hs, hxbc, hw, hwq, ⟨hwC, h⟩ | ⟨hwC, h⟩⟩ |
      ⟨x, rest, hs, hxbc, hno, h⟩
  · rw [h]; exact hI
  · -- push
    rw [h]
    have hDK : ∀ v, v ∈ DK (⟨w :: s.stk, s.fin, insert s(x, w) s.Q⟩ : DSt V) ↔ v = w ∨ v ∈ DK s := by
      intro v; simp [mem_DK]; tauto
    have hwstk : w ∉ s.stk := fun h' => hw (mem_DK.2 (Or.inl h'))
    have hwfin : w ∉ s.fin := fun h' => hw (mem_DK.2 (Or.inr h'))
    have hxK : x ∈ DK s := mem_DK.2 (Or.inl (by rw [hs]; simp))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hI.bfin, hI.cfin, ?_, ?_, ?_⟩
    · rcases hI.last with h0 | ⟨l, hl⟩
      · rw [hs] at h0; cases h0
      · exact Or.inr ⟨w :: l, by simp [hl]⟩
    · exact List.nodup_cons.2 ⟨hwstk, hI.nodup⟩
    · intro v hv
      simp only [List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact hwfin
      · exact hI.disj v hv
    · intro e he heC v hv
      rw [hDK]
      rcases Finset.mem_insert.1 he with rfl | he
      · rcases Sym2.mem_iff.1 hv with rfl | rfl
        · exact Or.inr hxK
        · exact Or.inl rfl
      · exact Or.inr (hI.openK e he heC v hv)
    · intro y hy w' hw'
      rw [hDK] at hw'
      push Not at hw'
      exact Finset.mem_insert_of_mem (hI.finQ y hy w' hw'.2)
    · intro e he
      rcases isLE_of_cons he with ⟨x', rest', hx', rfl⟩ | he
      · rw [hs] at hx'
        simp only [List.cons.injEq] at hx'
        obtain ⟨rfl, -⟩ := hx'
        rw [Sym2.eq_swap]
        exact ⟨hwC, Finset.mem_insert_self _ _⟩
      · exact ⟨(hI.path e he).1, Finset.mem_insert_of_mem (hI.path e he).2⟩
    · intro hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · rfl
      · have := hI.bhead hb
        rw [hs] at this
        simp at this
        exact absurd (Or.inl this) hxbc
    · intro hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · rfl
      · have := hI.chead hc
        rw [hs] at this
        simp at this
        exact absurd (Or.inr this) hxbc
    · exact (hDK a).2 (Or.inr hI.aK)
  · -- query, closed edge
    rw [h]
    refine ⟨hI.last, hI.nodup, hI.disj, ?_, ?_, ?_, hI.bfin, hI.cfin, hI.bhead, hI.chead, hI.aK⟩
    · intro e he heC v hv
      rcases Finset.mem_insert.1 he with rfl | he
      · exact absurd heC hwC
      · exact hI.openK e he heC v hv
    · intro y hy w' hw'
      exact Finset.mem_insert_of_mem (hI.finQ y hy w' hw')
    · intro e he
      exact ⟨(hI.path e he).1, Finset.mem_insert_of_mem (hI.path e he).2⟩
  · -- pop
    rw [h]
    have hDK : ∀ v, v ∈ DK (⟨rest, insert x s.fin, s.Q⟩ : DSt V) ↔ v ∈ DK s := by
      intro v; simp [mem_DK, hs]; tauto
    have hnd := hI.nodup
    rw [hs] at hnd
    have hxrest : x ∉ rest := (List.nodup_cons.1 hnd).1
    refine ⟨?_, (List.nodup_cons.1 hnd).2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (hDK a).2 hI.aK⟩
    · rcases hI.last with h0 | ⟨l, hl⟩
      · rw [hs] at h0; cases h0
      · rw [hs] at hl
        cases l with
        | nil => simp at hl; exact Or.inl hl.2
        | cons z l => simp at hl; exact Or.inr ⟨l, hl.2⟩
    · intro v hv
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun h' => hxrest (h' ▸ hv), hI.disj v (by rw [hs]; simp [hv])⟩
    · intro e he heC v hv
      exact (hDK v).2 (hI.openK e he heC v hv)
    · intro y hy w' hw'
      rw [hDK] at hw'
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hno w' hw'
      · exact hI.finQ y hy w' hw'
    · intro e he
      exact hI.path e (by rw [hs]; exact isLE_cons x he)
    · simp only [Finset.mem_insert, not_or]
      exact ⟨fun h' => hxbc (Or.inl h'.symm), hI.bfin⟩
    · simp only [Finset.mem_insert, not_or]
      exact ⟨fun h' => hxbc (Or.inr h'.symm), hI.cfin⟩
    · intro hb
      have := hI.bhead (by rw [hs]; simp [hb])
      rw [hs] at this
      simp at this
      exact absurd (Or.inl this) hxbc
    · intro hc
      have := hI.chead (by rw [hs]; simp [hc])
      rw [hs] at this
      simp at this
      exact absurd (Or.inr this) hxbc

theorem inv_drun (a b c : V) (C : Finset (Sym2 V)) (hab : a ≠ b) (hac : a ≠ c) :
    ∀ t, Inv a b c C (drun a b c C t) := by
  intro t
  induction t with
  | zero => exact inv_init a b c C hab hac
  | succ t ih => exact inv_step a b c C _ ih

def Stopped (b c : V) (s : DSt V) : Prop := s.stk = [] ∨ ∃ x rest, s.stk = x :: rest ∧ (x = b ∨ x = c)

def pot (s : DSt V) : ℕ := s.Q.card + s.fin.card

theorem pot_le (s : DSt V) : pot s ≤ Fintype.card (Sym2 V) + Fintype.card V :=
  Nat.add_le_add (Finset.card_le_univ _) (Finset.card_le_univ _)

theorem step_progress (a b c : V) (C : Finset (Sym2 V)) (s : DSt V) (hI : Inv a b c C s) :
    (dstep b c C s = s ∧ Stopped b c s) ∨ pot s < pot (dstep b c C s) := by
  rcases dstep_cases b c C s with ⟨h, hst⟩ | ⟨x, rest, w, hs, hxbc, hw, hwq, ⟨hwC, h⟩ | ⟨hwC, h⟩⟩ |
      ⟨x, rest, hs, hxbc, hno, h⟩
  · exact Or.inl ⟨h, hst⟩
  · right; rw [h]; unfold pot; simp [Finset.card_insert_of_notMem hwq]
  · right; rw [h]; unfold pot; simp [Finset.card_insert_of_notMem hwq]
  · right; rw [h]; unfold pot
    have : x ∉ s.fin := hI.disj x (by rw [hs]; simp)
    simp [Finset.card_insert_of_notMem this]

theorem stopped_step (b c : V) (C : Finset (Sym2 V)) (s : DSt V) (h : Stopped b c s) :
    dstep b c C s = s := by
  rcases dstep_cases b c C s with ⟨h', -⟩ | ⟨x, rest, w, hs, hxbc, -⟩ | ⟨x, rest, hs, hxbc, -⟩
  · exact h'
  all_goals
    exfalso
    rcases h with h | ⟨x', rest', hs', hx'⟩
    · rw [hs] at h; cases h
    · rw [hs] at hs'; simp only [List.cons.injEq] at hs'; obtain ⟨rfl, rfl⟩ := hs'; exact hxbc hx'

theorem drun_stopped_or (a b c : V) (C : Finset (Sym2 V)) (hab : a ≠ b) (hac : a ≠ c) :
    ∀ t, Stopped b c (drun a b c C t) ∨ t ≤ pot (drun a b c C t) := by
  intro t
  induction t with
  | zero => right; exact Nat.zero_le _
  | succ t ih =>
    show Stopped b c (dstep b c C (drun a b c C t)) ∨ t + 1 ≤ pot (dstep b c C (drun a b c C t))
    by_cases hst : Stopped b c (drun a b c C t)
    · left; rw [stopped_step b c C _ hst]; exact hst
    · rcases step_progress a b c C _ (inv_drun a b c C hab hac t) with ⟨-, h⟩ | h
      · exact absurd h hst
      · right; rcases ih with ih | ih
        · exact absurd ih hst
        · omega

theorem drun_stopped (a b c : V) (C : Finset (Sym2 V)) (hab : a ≠ b) (hac : a ≠ c) :
    Stopped b c (drun a b c C (Fintype.card (Sym2 V) + Fintype.card V + 1)) := by
  rcases drun_stopped_or a b c C hab hac (Fintype.card (Sym2 V) + Fintype.card V + 1) with h | h
  · exact h
  · have := pot_le (drun a b c C (Fintype.card (Sym2 V) + Fintype.card V + 1)); omega

theorem cpart {a b c : V} {C : Finset (Sym2 V)} {s : DSt V} (hI : Inv a b c C s)
    (D : Finset (Sym2 V)) (hD : ∀ e ∈ s.Q, e ∈ D → e ∈ C) {u v : V} (huv : Conn D u v)
    (hu : u ∉ DK s) (hv : v ∈ DK s) : ∃ y ∈ s.stk, Conn (D \ s.Q) u y := by
  obtain ⟨p⟩ := huv
  induction p with
  | nil => exact absurd hv hu
  | @cons u x v hadj p ih =>
    rw [SimpleGraph.fromEdgeSet_adj] at hadj
    have hD' : s(u, x) ∈ D := by exact_mod_cast hadj.1
    have he : s(u, x) ∉ s.Q := fun hq => hu (hI.openK _ hq (hD _ hq hD') u (Sym2.mem_mk_left _ _))
    have h1 : Conn (D \ s.Q) u x := conn_edge (Finset.mem_sdiff.2 ⟨hD', he⟩)
    by_cases hx : x ∈ DK s
    · rcases mem_DK.1 hx with hx | hx
      · exact ⟨x, hx, h1⟩
      · exact absurd (by rw [Sym2.eq_swap]; exact hI.finQ x hx u hu) he
    · obtain ⟨y, hy, hc⟩ := ih hx hv
      exact ⟨y, hy, conn_trans h1 hc⟩

open FinBern in
/-- the disjoint-witness property at a stopped state whose stack top is `h1`, for a vertex `o`
outside the explored region. -/
theorem witness {a b c : V} {C : Finset (Sym2 V)} {s : DSt V} (hI : Inv a b c C s)
    {h1 o : V} (hhead : s.stk.head? = some h1) (ho : o ∉ DK s) (C₂ : Finset (Sym2 V))
    (hC : Conn C a o) (hC' : Conn (splice s.Q C C₂) a o) :
    (∃ I J : Finset (Sym2 V), I ⊆ C ∧ J ⊆ splice s.Q C C₂ ∧ I ∩ J ∩ s.Q = ∅ ∧
        Conn I a o ∧ Conn J h1 o) ∨
    (∃ I J : Finset (Sym2 V), I ⊆ C ∧ J ⊆ splice s.Q C C₂ ∧ I ∩ J ∩ s.Q = ∅ ∧
        Conn I h1 o ∧ Conn J a o) := by
  classical
  set C' := splice s.Q C C₂ with hC'def
  have hspl : ∀ e, e ∈ C' ↔ (e ∈ C ∧ e ∈ s.Q) ∨ (e ∈ C₂ ∧ e ∉ s.Q) := by
    intro e; simp [hC'def, splice]
  have hD1 : ∀ e ∈ s.Q, e ∈ C → e ∈ C := fun e _ h => h
  have hD2 : ∀ e ∈ s.Q, e ∈ C' → e ∈ C := by
    intro e he h; rcases (hspl e).1 h with h | h
    · exact h.1
    · exact absurd he h.2
  obtain ⟨y1, hy1, hc1⟩ := cpart hI C hD1 (conn_symm hC) ho hI.aK
  obtain ⟨y2, hy2, hc2⟩ := cpart hI C' hD2 (conn_symm hC') ho hI.aK
  obtain ⟨L1, L2, hsplit⟩ := List.append_of_mem hy1
  have hnd : (L1 ++ y1 :: L2).Nodup := hsplit ▸ hI.nodup
  -- a is on the `y1 :: L2` side, h1 on the `L1 ++ [y1]` side
  have ha : a ∈ y1 :: L2 := by
    rcases hI.last with h0 | ⟨l, hl⟩
    · rw [h0] at hy1; simp at hy1
    · rw [hsplit] at hl
      rcases List.eq_nil_or_concat L2 with rfl | ⟨L, z, rfl⟩
      · have := congrArg List.getLast? hl; simp at this; simp [this]
      · simp only [List.concat_eq_append] at hl ⊢
        have h2 := List.append_inj' (show (L1 ++ y1 :: L) ++ [z] = l ++ [a] by simpa using hl) rfl
        have hz : z = a := by simpa using h2.2
        simp [hz]
  have hh : h1 ∈ L1 ++ [y1] := by
    rw [hsplit] at hhead
    cases L1 with
    | nil => simp at hhead; simp [hhead]
    | cons z L1 => simp at hhead; simp [hhead]
  have hy2' : y2 ∈ L1 ++ [y1] ∨ y2 ∈ y1 :: L2 := by
    rw [hsplit] at hy2; simp at hy2 ⊢; tauto
  have hpath : ∀ e, IsLE (L1 ++ y1 :: L2) e → e ∈ C ∧ e ∈ s.Q := by
    intro e he; rw [← hsplit] at he; exact hI.path e he
  have hA : ∀ e, IsLE (L1 ++ [y1]) e → e ∈ C ∧ e ∈ s.Q := fun e he =>
    hpath e (by rw [show L1 ++ y1 :: L2 = (L1 ++ [y1]) ++ L2 by simp]; exact isLE_append_left he)
  have hB : ∀ e, IsLE (y1 :: L2) e → e ∈ C ∧ e ∈ s.Q := fun e he =>
    hpath e (isLE_append_right he)
  -- edge sets of the two halves of the path
  set PA : Finset (Sym2 V) := Finset.univ.filter (fun e => IsLE (L1 ++ [y1]) e)
  set PB : Finset (Sym2 V) := Finset.univ.filter (fun e => IsLE (y1 :: L2) e)
  have hPAC : ∀ e ∈ PA, e ∈ C ∧ e ∈ s.Q := fun e he => hA e (Finset.mem_filter.1 he).2
  have hPBC : ∀ e ∈ PB, e ∈ C ∧ e ∈ s.Q := fun e he => hB e (Finset.mem_filter.1 he).2
  have hPAB : ∀ e ∈ PA, e ∈ PB → False := fun e h1 h2 =>
    isLE_split_disjoint hnd (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
  have hdisj : ∀ (X Y : Finset (Sym2 V)) (P P' : Finset (Sym2 V)), (∀ e ∈ P, e ∈ P' → False) →
      (X \ s.Q ∪ P) ∩ (Y \ s.Q ∪ P') ∩ s.Q = ∅ := by
    intro X Y P P' hPP
    ext e
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.notMem_empty,
      iff_false]
    tauto
  have hsubC : ∀ P : Finset (Sym2 V), (∀ e ∈ P, e ∈ C ∧ e ∈ s.Q) → C \ s.Q ∪ P ⊆ C := by
    intro P hP e he
    rcases Finset.mem_union.1 he with he | he
    · exact (Finset.mem_sdiff.1 he).1
    · exact (hP e he).1
  have hsubC' : ∀ P : Finset (Sym2 V), (∀ e ∈ P, e ∈ C ∧ e ∈ s.Q) → C' \ s.Q ∪ P ⊆ C' := by
    intro P hP e he
    rcases Finset.mem_union.1 he with he | he
    · exact (Finset.mem_sdiff.1 he).1
    · exact (hspl e).2 (Or.inl (hP e he))
  have hconnP : ∀ (X : Finset (Sym2 V)) (L : List V) (P : Finset (Sym2 V)),
      (∀ e, IsLE L e → e ∈ P) → ∀ u ∈ L, ∀ v ∈ L, Conn (X \ s.Q ∪ P) u v := by
    intro X L P hLP u hu v hv
    exact conn_of_isLE (fun e he => Finset.mem_union_right _ (hLP e he)) u hu v hv
  have hLA : ∀ e, IsLE (L1 ++ [y1]) e → e ∈ PA := fun e he => Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩
  have hLB : ∀ e, IsLE (y1 :: L2) e → e ∈ PB := fun e he => Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩
  rcases hy2' with hy2' | hy2'
  · -- I : c → y1 → a (in C) ; J : c → y2 → h1 (in C')
    left
    refine ⟨C \ s.Q ∪ PB, C' \ s.Q ∪ PA, hsubC PB hPBC, hsubC' PA hPAC,
      hdisj C C' PB PA (fun e h1 h2 => hPAB e h2 h1), ?_, ?_⟩
    · exact conn_symm (conn_trans (conn_mono Finset.subset_union_left hc1)
        (hconnP C _ PB hLB y1 (by simp) a ha))
    · exact conn_symm (conn_trans (conn_mono Finset.subset_union_left hc2)
        (hconnP C' _ PA hLA y2 hy2' h1 hh))
  · -- I : c → y1 → h1 (in C) ; J : c → y2 → a (in C')
    right
    refine ⟨C \ s.Q ∪ PA, C' \ s.Q ∪ PB, hsubC PA hPAC, hsubC' PB hPBC,
      hdisj C C' PA PB hPAB, ?_, ?_⟩
    · exact conn_symm (conn_trans (conn_mono Finset.subset_union_left hc1)
        (hconnP C _ PA hLA y1 (by simp) h1 hh))
    · exact conn_symm (conn_trans (conn_mono Finset.subset_union_left hc2)
        (hconnP C' _ PB hLB y2 hy2' a ha))

theorem conn_of_head {a b c : V} {C : Finset (Sym2 V)} {s : DSt V} (hI : Inv a b c C s) {h1 : V}
    (hhead : s.stk.head? = some h1) : Conn C a h1 := by
  have hh1 : h1 ∈ s.stk := by
    cases hs : s.stk with
    | nil => rw [hs] at hhead; cases hhead
    | cons x rest => rw [hs] at hhead; simp at hhead; simp [hhead]
  have ha : a ∈ s.stk := by
    rcases hI.last with h0 | ⟨l, hl⟩
    · rw [h0] at hh1; simp at hh1
    · rw [hl]; simp
  exact conn_of_isLE (fun e he => (hI.path e he).1) a ha h1 hh1

theorem notMem_DK_other {a b c : V} {C : Finset (Sym2 V)} {s : DSt V} (hI : Inv a b c C s)
    {h1 o : V} (hhead : s.stk.head? = some h1) (hne : h1 ≠ o)
    (hohead : o ∈ s.stk → s.stk.head? = some o) (hofin : o ∉ s.fin) : o ∉ DK s := by
  intro h
  rcases mem_DK.1 h with h | h
  · have := hohead h; rw [hhead] at this; exact hne (Option.some_inj.1 this)
  · exact hofin h

end GladkovDFS
end InflMaxAdapt

open InflMaxAdapt InflMaxAdapt.GladkovDFS InflMaxAdapt.FinBern in
theorem solution {V : Type} [Fintype V] [DecidableEq V] (a b c : V)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ (Sq : ℕ → Finset (Sym2 V) → Finset (Sym2 V)) (N : ℕ)
      (Rb Rc : Finset (Sym2 V) → Prop),
      (∀ C, Sq 0 C = ∅) ∧
      (∀ t C, Sq t C ⊆ Sq (t + 1) C) ∧
      (∀ t C, (Sq (t + 1) C \ Sq t C).card ≤ 1) ∧
      (∀ t C C', C ∩ Sq t C = C' ∩ Sq t C → Sq (t + 1) C' = Sq (t + 1) C) ∧
      (∀ C C', C ∩ Sq N C = C' ∩ Sq N C → ((Rb C' ↔ Rb C) ∧ (Rc C' ↔ Rc C))) ∧
      (∀ C, ¬ (Rb C ∧ Rc C)) ∧
      (∀ C, Rb C → Conn C a b) ∧
      (∀ C, Rc C → Conn C a c) ∧
      (∀ C, Conn C a b → Rb C ∨ Rc C) ∧
      (∀ C C₂, Rb C → Conn C a c → Conn (splice (Sq N C) C C₂) a c →
        (∃ I J : Finset (Sym2 V), I ⊆ C ∧ J ⊆ splice (Sq N C) C C₂ ∧ I ∩ J ∩ Sq N C = ∅ ∧
            Conn I a c ∧ Conn J b c) ∨
        (∃ I J : Finset (Sym2 V), I ⊆ C ∧ J ⊆ splice (Sq N C) C C₂ ∧ I ∩ J ∩ Sq N C = ∅ ∧
            Conn I b c ∧ Conn J a c)) ∧
      (∀ C C₂, Rc C → Conn C a b → Conn (splice (Sq N C) C C₂) a b →
        (∃ I J : Finset (Sym2 V), I ⊆ C ∧ J ⊆ splice (Sq N C) C C₂ ∧ I ∩ J ∩ Sq N C = ∅ ∧
            Conn I a b ∧ Conn J c b) ∨
        (∃ I J : Finset (Sym2 V), I ⊆ C ∧ J ⊆ splice (Sq N C) C C₂ ∧ I ∩ J ∩ Sq N C = ∅ ∧
            Conn I c b ∧ Conn J a b)) := by
  set N := Fintype.card (Sym2 V) + Fintype.card V + 1 with hN
  refine ⟨fun t C => (drun a b c C t).Q, N, fun C => (drun a b c C N).stk.head? = some b,
    fun C => (drun a b c C N).stk.head? = some c, fun C => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t C; exact dstep_Q_mono b c C _
  · intro t C; exact dstep_Q_card b c C _
  · intro t C C' h
    have := drun_det a b c C C' t h
    show (dstep b c C' (drun a b c C' t)).Q = (dstep b c C (drun a b c C t)).Q
    rw [this]; exact dstep_Q b c C' C _
  · intro C C' h
    have := drun_det a b c C C' N h
    show ((drun a b c C' N).stk.head? = some b ↔ _) ∧ ((drun a b c C' N).stk.head? = some c ↔ _)
    rw [this]; exact ⟨Iff.rfl, Iff.rfl⟩
  · intro C ⟨h1, h2⟩
    simp only at h1 h2
    rw [h1] at h2; exact hbc (Option.some_inj.1 h2)
  · intro C h; exact conn_of_head (inv_drun a b c C hab hac N) h
  · intro C h; exact conn_of_head (inv_drun a b c C hab hac N) h
  · intro C hconn
    have hI := inv_drun a b c C hab hac N
    rcases drun_stopped a b c C hab hac with h0 | ⟨x, rest, hs, hx⟩
    · exfalso
      have hb : b ∉ DK (drun a b c C N) := by
        intro h
        rcases mem_DK.1 h with h | h
        · rw [h0] at h; simp at h
        · exact hI.bfin h
      obtain ⟨y, hy, -⟩ := cpart hI C (fun e _ h => h) (conn_symm hconn) hb hI.aK
      rw [h0] at hy; simp at hy
    · show (drun a b c C N).stk.head? = some b ∨ (drun a b c C N).stk.head? = some c
      rw [hs]; simpa using hx
  · intro C C₂ hRb hC hC'
    have hI := inv_drun a b c C hab hac N
    exact witness hI hRb (notMem_DK_other hI hRb hbc hI.chead hI.cfin) C₂ hC hC'
  · intro C C₂ hRc hC hC'
    have hI := inv_drun a b c C hab hac N
    exact witness hI hRc (notMem_DK_other hI hRc (Ne.symm hbc) hI.bhead hI.bfin) C₂ hC hC'
