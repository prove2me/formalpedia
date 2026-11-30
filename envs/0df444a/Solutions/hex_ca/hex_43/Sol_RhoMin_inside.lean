-- Prove2me | solution 1 for RhoMin.inside
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-11-28T12:59:30.839037+00:00
-- url     : https://prove2.me/submissions/7f388751-37dd-4591-996d-d6198c3a4d61

import Definitions.hex_a7.hex_e6.Def_RhoMin_Defs
import Definitions.hex_c0.hex_57.Def_RhoMin_Dir
import Definitions.hex_94.hex_b5.Def_RhoMin_Piece
import Definitions.hex_e2.hex_48.Def_RhoMin_Orient
import Definitions.hex_32.hex_1e.Def_RhoMin_Gadget
import Definitions.hex_e4.hex_fe.Def_RhoMin_Every
import Definitions.hex_a5.hex_cc.Def_RhoMin_Split
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count

namespace RhoMin

variable {V : Type*} [DecidableEq V]

set_option linter.unusedSectionVars false

variable {A : V → V → Prop}

theorem walk_cons_iff (x : V) (l : List V) :
    Walk A (x :: l) ↔ Walk A l ∧ ∀ y ∈ l.head?, A x y := by
  cases l with
  | nil => simp [Walk]
  | cons y l => simp [Walk, and_comm]

theorem walk_append : ∀ (l₁ l₂ : List V), Walk A (l₁ ++ l₂) ↔
    Walk A l₁ ∧ Walk A l₂ ∧ ∀ x ∈ l₁.getLast?, ∀ y ∈ l₂.head?, A x y
  | [], l₂ => by simp [Walk]
  | [x], l₂ => by
    rw [List.singleton_append, walk_cons_iff]; simp [Walk]
  | x :: y :: l, l₂ => by
    have ih := walk_append (y :: l) l₂
    show (A x y ∧ Walk A ((y :: l) ++ l₂)) ↔ (A x y ∧ Walk A (y :: l)) ∧ Walk A l₂ ∧
      ∀ a ∈ (x :: y :: l).getLast?, ∀ b ∈ l₂.head?, A a b
    rw [ih, List.getLast?_cons_cons]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2⟩, h3, h4⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h1, h2, h3, h4⟩

theorem Walk.left {l₁ l₂ : List V} (h : Walk A (l₁ ++ l₂)) : Walk A l₁ := ((walk_append _ _).1 h).1
theorem Walk.right {l₁ l₂ : List V} (h : Walk A (l₁ ++ l₂)) : Walk A l₂ :=
  ((walk_append _ _).1 h).2.1

/-- The arc into the vertex after `s`. -/
theorem Walk.junc_left {s t : List V} {p : V} (h : Walk A (s ++ p :: t)) (hs : s ≠ []) :
    A (s.getLast hs) p := by
  have := ((walk_append _ _).1 h).2.2 (s.getLast hs) (by simp [List.getLast?_eq_some_getLast hs]) p (by simp)
  exact this

/-- The arc out of the vertex before `t`. -/
theorem Walk.junc_right {t : List V} {p : V} (h : Walk A (p :: t)) (ht : t ≠ []) :
    A p (t.head ht) := by
  rw [walk_cons_iff] at h
  exact h.2 _ (by simp [List.head?_eq_some_head ht])

/-- A walk avoiding the ports `T` stays inside `S` or outside `S`. -/
theorem allin_or_allout (X S T : Finset V)
    (hS : ∀ u v, u ∈ X → v ∈ X → A u v → u ∉ T → v ∉ T → (u ∈ S ↔ v ∈ S)) :
    ∀ l : List V, Walk A l → (∀ x ∈ l, x ∈ X) → (∀ x ∈ l, x ∉ T) →
      (∀ x ∈ l, x ∈ S) ∨ (∀ x ∈ l, x ∉ S)
  | [], _, _, _ => Or.inl (by simp)
  | [x], _, _, _ => by by_cases h : x ∈ S <;> simp [h]
  | x :: y :: l, hw, hX, hT => by
    have hw' : Walk A (y :: l) := hw.2
    have ih := allin_or_allout X S T hS (y :: l) hw' (fun z hz => hX z (by simp [hz]))
      (fun z hz => hT z (by simp [hz]))
    have hxy := hS x y (hX x (by simp)) (hX y (by simp)) hw.1 (hT x (by simp)) (hT y (by simp))
    rcases ih with ih | ih
    · left; intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hxy.2 (ih y (by simp))
      · exact ih z hz
    · right; intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact fun h => ih y (by simp) (hxy.1 h)
      · exact ih z hz

/-- A list without repetitions, split at two distinct vertices. -/
theorem split2 (l : List V) (p q : V) (hpq : p ≠ q) :
    (p ∉ l ∧ q ∉ l) ∨ (∃ s t, l = s ++ p :: t ∧ q ∉ l) ∨ (∃ s t, l = s ++ q :: t ∧ p ∉ l) ∨
      (∃ s m t, l = s ++ p :: (m ++ q :: t)) ∨ (∃ s m t, l = s ++ q :: (m ++ p :: t)) := by
  by_cases hp : p ∈ l <;> by_cases hq : q ∈ l
  · obtain ⟨s, t, rfl⟩ := List.append_of_mem hp
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨s1, m, rfl⟩ := List.append_of_mem hq
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨s1, m, t, by simp⟩)))
    · rcases List.mem_cons.1 hq with hq | hq
      · exact absurd hq.symm hpq
      · obtain ⟨m, t1, rfl⟩ := List.append_of_mem hq
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s, m, t1, rfl⟩)))
  · obtain ⟨s, t, rfl⟩ := List.append_of_mem hp
    exact Or.inr (Or.inl ⟨s, t, rfl, hq⟩)
  · obtain ⟨s, t, rfl⟩ := List.append_of_mem hq
    exact Or.inr (Or.inr (Or.inl ⟨s, t, rfl, hp⟩))
  · exact Or.inl ⟨hp, hq⟩
end RhoMin

namespace RhoMin

variable {A : ℕ → ℕ → Prop}

theorem isEnd_head (s r : List ℕ) (hs : s ≠ []) : IsEnd (s.head hs) (s ++ r) := by
  left; cases s with
  | nil => exact absurd rfl hs
  | cons x s => simp

theorem isEnd_last (r t : List ℕ) (ht : t ≠ []) : IsEnd (t.getLast ht) (r ++ t) := by
  right; rw [List.getLast?_append, List.getLast?_eq_some_getLast ht]; simp

theorem seg_in {X S T : Finset ℕ}
    (hS : ∀ u v, u ∈ X → v ∈ X → A u v → u ∉ T → v ∉ T → (u ∈ S ↔ v ∈ S))
    {s : List ℕ} (hw : Walk A s) (hX : ∀ x ∈ s, x ∈ X) (hT : ∀ x ∈ s, x ∉ T)
    {e : ℕ} (he : e ∈ s) (heS : e ∈ S) : ∀ x ∈ s, x ∈ S := by
  rcases allin_or_allout X S T hS s hw hX hT with h' | h'
  · exact h'
  · exact absurd heS (h' e he)

/-- Everything about `Q = s ++ p :: t`. -/
theorem decomp1 {Q s t : List ℕ} {p : ℕ} (hQ : Q = s ++ p :: t) (hnd : Q.Nodup) (hw : Walk A Q) :
    Walk A s ∧ Walk A t ∧ s.Nodup ∧ t.Nodup ∧ p ∉ s ∧ p ∉ t ∧ (∀ x ∈ s, x ∉ t) ∧
    (∀ hs : s ≠ [], A (s.getLast hs) p) ∧ (∀ ht : t ≠ [], A p (t.head ht)) ∧
    (∀ hs : s ≠ [], IsEnd (s.head hs) Q) ∧ (∀ ht : t ≠ [], IsEnd (t.getLast ht) Q) := by
  subst hQ
  have hpt : Walk A (p :: t) := hw.right
  refine ⟨hw.left, (walk_cons_iff p t).1 hpt |>.1, by grind, by grind, by grind, by grind, by grind,
    fun hs => hw.junc_left hs, fun ht => hpt.junc_right ht, fun hs => isEnd_head s _ hs,
    fun ht => ?_⟩
  have := isEnd_last (s ++ [p]) t ht
  simpa using this

/-- Everything about `Q = s ++ p :: (m ++ q :: t)`. -/
theorem decomp2 {Q s m t : List ℕ} {p q : ℕ} (hQ : Q = s ++ p :: (m ++ q :: t)) (hnd : Q.Nodup)
    (hw : Walk A Q) :
    Walk A s ∧ Walk A m ∧ Walk A t ∧ s.Nodup ∧ m.Nodup ∧ t.Nodup ∧
    p ∉ s ∧ p ∉ m ∧ p ∉ t ∧ q ∉ s ∧ q ∉ m ∧ q ∉ t ∧ (∀ x ∈ s, x ∉ t) ∧
    (∀ hs : s ≠ [], A (s.getLast hs) p) ∧ (∀ hm : m ≠ [], A p (m.head hm)) ∧
    (∀ hm : m ≠ [], A (m.getLast hm) q) ∧ (∀ ht : t ≠ [], A q (t.head ht)) ∧
    (∀ hs : s ≠ [], IsEnd (s.head hs) Q) ∧ (∀ ht : t ≠ [], IsEnd (t.getLast ht) Q) := by
  subst hQ
  have h1 : Walk A (p :: (m ++ q :: t)) := hw.right
  have h2 : Walk A (m ++ q :: t) := ((walk_cons_iff _ _).1 h1).1
  have h3 : Walk A (q :: t) := h2.right
  refine ⟨hw.left, h2.left, ((walk_cons_iff _ _).1 h3).1, by grind, by grind, by grind, by grind,
    by grind, by grind, by grind, by grind, by grind, by grind,
    fun hs => hw.junc_left hs, fun hm => ?_, fun hm => h2.junc_left hm, fun ht => h3.junc_right ht,
    fun hs => isEnd_head s _ hs, fun ht => ?_⟩
  · have := h1.junc_right (t := m ++ q :: t) (by simp)
    rwa [List.head_append_of_ne_nil hm] at this
  · have := isEnd_last (s ++ p :: m ++ [q]) t ht
    simpa using this

theorem not_mem_pair {x p q : ℕ} (h1 : x ≠ p) (h2 : x ≠ q) : x ∉ ({p, q} : Finset ℕ) := by
  simp [h1, h2]

variable {C : ChainData}

theorem portsI (hC : IsChain A C) {j : ℕ} (hj : j < C.K) :
    ∀ u v, u ∈ C.X → v ∈ C.X → A u v → u ∉ ({C.a j, C.b j} : Finset ℕ) →
      v ∉ ({C.a j, C.b j} : Finset ℕ) → (u ∈ C.I j ↔ v ∈ C.I j) := by
  intro u v hu hv huv hut hvt
  constructor
  · intro huI; by_contra hvI
    rcases hC.outI j hj u v hu hv huI hvI huv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at hvt
  · intro hvI; by_contra huI
    rcases hC.inI j hj u v hu hv huI hvI huv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp at hut

theorem head?_left (s r : List ℕ) (hs : s ≠ []) : (s ++ r).head? = some (s.head hs) := by
  cases s with
  | nil => exact absurd rfl hs
  | cons x s => simp

theorem getLast?_right (r t : List ℕ) (ht : t ≠ []) : (r ++ t).getLast? = some (t.getLast ht) := by
  rw [List.getLast?_append, List.getLast?_eq_some_getLast ht]; simp
end RhoMin

open RhoMin
variable {A : ℕ → ℕ → Prop}
variable {C : ChainData}

theorem solution (hC : IsChain A C) {j : ℕ} (hj : j < C.K) {R Mm : ℕ}
    (hR : BoundR A (C.I j) R) (hM : BoundM A (C.I j) (C.c j) (C.w j) Mm)
    {Q : List ℕ} (hnd : Q.Nodup) (hw : Walk A Q) (hX : ∀ x ∈ Q, x ∈ C.X)
    (hh : ∀ x ∈ Q.head?, x ∈ C.I j) (hl : ∀ x ∈ Q.getLast?, x ∈ C.I j) :
    Q.length ≤ max R (Mm + 1) := by
  have hab := hC.ab j hj
  have haI := hC.aI j hj
  have hbI := hC.bI j hj
  have hS := portsI hC hj
  rcases split2 Q (C.a j) (C.b j) hab with
    ⟨hp, hq⟩ | ⟨s, t, hQ, hq⟩ | ⟨s, t, hQ, hp⟩ | ⟨s, m, t, hQ⟩ | ⟨s, m, t, hQ⟩
  · by_cases hQ0 : Q = []
    · subst hQ0; simp
    have hall := seg_in hS hw hX
      (fun x hx => not_mem_pair (fun e => hp (e ▸ hx)) (fun e => hq (e ▸ hx)))
      (List.head_mem hQ0) (hh _ (List.head?_eq_some_head hQ0))
    exact (hR Q hnd hw hall).trans (le_max_left _ _)
  · obtain ⟨hws, hwt, hnds, hndt, hps, hpt, hst, hjs, hjt, -, -⟩ := decomp1 hQ hnd hw
    subst hQ
    have hsX : ∀ x ∈ s, x ∈ C.X := fun x hx => hX x (by simp [hx])
    have htX : ∀ x ∈ t, x ∈ C.X := fun x hx => hX x (by simp [hx])
    have hgX : C.a j ∈ C.X := hX _ (by simp)
    have hs0 : s ≠ [] := by rintro rfl; exact haI (hh _ (by simp))
    have ht0 : t ≠ [] := by rintro rfl; exact haI (hl _ (by simp))
    have hsI := seg_in hS hws hsX (fun x hx => not_mem_pair (fun e => hps (e ▸ hx)) (fun e => hq (by simp [← e, hx]))) (List.head_mem hs0) (hh _ (head?_left s _ hs0))
    have htI := seg_in hS hwt htX (fun x hx => not_mem_pair (fun e => hpt (e ▸ hx)) (fun e => hq (by simp [← e, hx]))) (List.getLast_mem ht0)
      (hl _ (by rw [show s ++ C.a j :: t = (s ++ [C.a j]) ++ t by simp]; exact getLast?_right _ t ht0))
    have e1 := hC.outI j hj _ _ (hsX _ (List.getLast_mem hs0)) hgX (hsI _ (List.getLast_mem hs0)) haI
      (hjs hs0)
    have e2 := hC.inI j hj _ _ hgX (htX _ (List.head_mem ht0)) haI (htI _ (List.head_mem ht0)) (hjt ht0)
    have hlen : s.length + t.length ≤ Mm := by
      rcases e1 with ⟨e1, -⟩ | ⟨-, h⟩
      swap; · exact absurd h hab
      rcases e2 with ⟨-, e2⟩ | ⟨h, -⟩
      swap; · exact absurd h hab
      exact hM s t hnds hndt hws hwt hsI htI hst
        (Or.inr (by rw [List.getLast?_eq_some_getLast hs0, e1]))
        (Or.inl (by rw [List.head?_eq_some_head ht0, e2]))
    refine le_max_of_le_right ?_
    simp only [List.length_append, List.length_cons]
    omega
  · obtain ⟨hws, hwt, hnds, hndt, hps, hpt, hst, hjs, hjt, -, -⟩ := decomp1 hQ hnd hw
    subst hQ
    have hsX : ∀ x ∈ s, x ∈ C.X := fun x hx => hX x (by simp [hx])
    have htX : ∀ x ∈ t, x ∈ C.X := fun x hx => hX x (by simp [hx])
    have hgX : C.b j ∈ C.X := hX _ (by simp)
    have hs0 : s ≠ [] := by rintro rfl; exact hbI (hh _ (by simp))
    have ht0 : t ≠ [] := by rintro rfl; exact hbI (hl _ (by simp))
    have hsI := seg_in hS hws hsX (fun x hx => not_mem_pair (fun e => hp (by simp [← e, hx])) (fun e => hps (e ▸ hx))) (List.head_mem hs0) (hh _ (head?_left s _ hs0))
    have htI := seg_in hS hwt htX (fun x hx => not_mem_pair (fun e => hp (by simp [← e, hx])) (fun e => hpt (e ▸ hx))) (List.getLast_mem ht0)
      (hl _ (by rw [show s ++ C.b j :: t = (s ++ [C.b j]) ++ t by simp]; exact getLast?_right _ t ht0))
    have e1 := hC.outI j hj _ _ (hsX _ (List.getLast_mem hs0)) hgX (hsI _ (List.getLast_mem hs0)) hbI
      (hjs hs0)
    have e2 := hC.inI j hj _ _ hgX (htX _ (List.head_mem ht0)) hbI (htI _ (List.head_mem ht0)) (hjt ht0)
    have hlen : s.length + t.length ≤ Mm := by
      rcases e1 with ⟨-, h⟩ | ⟨e1, -⟩
      · exact absurd h.symm hab
      rcases e2 with ⟨h, -⟩ | ⟨-, e2⟩
      · exact absurd h.symm hab
      have := hM t s hndt hnds hwt hws htI hsI (fun x hx hxs => hst x hxs hx)
        (Or.inl (by rw [List.head?_eq_some_head ht0, e2]))
        (Or.inr (by rw [List.getLast?_eq_some_getLast hs0, e1]))
      omega
    refine le_max_of_le_right ?_
    simp only [List.length_append, List.length_cons]
    omega
  · obtain ⟨hws, hwm, hwt, hnds, hndm, hndt, hps, hpm, hpt, hqs, hqm, hqt, hst, hjs, -, -, hjt,
      -, -⟩ := decomp2 hQ hnd hw
    subst hQ
    have hsX : ∀ x ∈ s, x ∈ C.X := fun x hx => hX x (by simp [hx])
    have htX : ∀ x ∈ t, x ∈ C.X := fun x hx => hX x (by simp [hx])
    have hgX : C.a j ∈ C.X := hX _ (by simp)
    have hg'X : C.b j ∈ C.X := hX _ (by simp)
    have hs0 : s ≠ [] := by rintro rfl; exact haI (hh _ (by simp))
    have ht0 : t ≠ [] := by
      rintro rfl; apply hbI; apply hl
      rw [show s ++ C.a j :: (m ++ [C.b j]) = (s ++ C.a j :: m) ++ [C.b j] by simp]
      exact getLast?_right _ [C.b j] (by simp)
    have hsI := seg_in hS hws hsX (fun x hx => not_mem_pair (fun e => hps (e ▸ hx)) (fun e => hqs (e ▸ hx))) (List.head_mem hs0) (hh _ (head?_left s _ hs0))
    have htI := seg_in hS hwt htX (fun x hx => not_mem_pair (fun e => hpt (e ▸ hx)) (fun e => hqt (e ▸ hx))) (List.getLast_mem ht0)
      (hl _ (by
        rw [show s ++ C.a j :: (m ++ C.b j :: t) = (s ++ C.a j :: m ++ [C.b j]) ++ t by simp]
        exact getLast?_right _ t ht0))
    have e1 := hC.outI j hj _ _ (hsX _ (List.getLast_mem hs0)) hgX (hsI _ (List.getLast_mem hs0)) haI
      (hjs hs0)
    have e2 := hC.inI j hj _ _ hg'X (htX _ (List.head_mem ht0)) hbI (htI _ (List.head_mem ht0)) (hjt ht0)
    exfalso
    rcases e1 with ⟨e1, h1⟩ | ⟨e1, h1⟩ <;> rcases e2 with ⟨h2, e2⟩ | ⟨h2, e2⟩
    all_goals first
      | exact hab h1 | exact hab h1.symm | exact hab h2 | exact hab h2.symm
      | exact hst _ (List.getLast_mem hs0) (by rw [e1, ← e2]; exact List.head_mem ht0)
  · obtain ⟨hws, hwm, hwt, hnds, hndm, hndt, hps, hpm, hpt, hqs, hqm, hqt, hst, hjs, -, -, hjt,
      -, -⟩ := decomp2 hQ hnd hw
    subst hQ
    have hsX : ∀ x ∈ s, x ∈ C.X := fun x hx => hX x (by simp [hx])
    have htX : ∀ x ∈ t, x ∈ C.X := fun x hx => hX x (by simp [hx])
    have hgX : C.b j ∈ C.X := hX _ (by simp)
    have hg'X : C.a j ∈ C.X := hX _ (by simp)
    have hs0 : s ≠ [] := by rintro rfl; exact hbI (hh _ (by simp))
    have ht0 : t ≠ [] := by
      rintro rfl; apply haI; apply hl
      rw [show s ++ C.b j :: (m ++ [C.a j]) = (s ++ C.b j :: m) ++ [C.a j] by simp]
      exact getLast?_right _ [C.a j] (by simp)
    have hsI := seg_in hS hws hsX (fun x hx => not_mem_pair (fun e => hqs (e ▸ hx)) (fun e => hps (e ▸ hx))) (List.head_mem hs0) (hh _ (head?_left s _ hs0))
    have htI := seg_in hS hwt htX (fun x hx => not_mem_pair (fun e => hqt (e ▸ hx)) (fun e => hpt (e ▸ hx))) (List.getLast_mem ht0)
      (hl _ (by
        rw [show s ++ C.b j :: (m ++ C.a j :: t) = (s ++ C.b j :: m ++ [C.a j]) ++ t by simp]
        exact getLast?_right _ t ht0))
    have e1 := hC.outI j hj _ _ (hsX _ (List.getLast_mem hs0)) hgX (hsI _ (List.getLast_mem hs0)) hbI
      (hjs hs0)
    have e2 := hC.inI j hj _ _ hg'X (htX _ (List.head_mem ht0)) haI (htI _ (List.head_mem ht0)) (hjt ht0)
    exfalso
    rcases e1 with ⟨e1, h1⟩ | ⟨e1, h1⟩ <;> rcases e2 with ⟨h2, e2⟩ | ⟨h2, e2⟩
    all_goals first
      | exact hab h1 | exact hab h1.symm | exact hab h2 | exact hab h2.symm
      | exact hst _ (List.getLast_mem hs0) (by rw [e1, ← e2]; exact List.head_mem ht0)
