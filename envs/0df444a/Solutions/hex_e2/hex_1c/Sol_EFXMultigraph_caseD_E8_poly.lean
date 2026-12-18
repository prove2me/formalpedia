-- Prove2me | solution 1 for EFXMultigraph.caseD_E8_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:40:11.06048+00:00
-- url     : https://prove2.me/submissions/4d9dc8ad-af06-4e6a-b167-320b28dce769

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases
import Definitions.hex_32.hex_4f.Def_EFXMultigraph_CaseDProps
import Definitions.hex_d8.hex_ba.Def_EFXMultigraph_CaseDDual
import Definitions.hex_ff.hex_33.Def_EFXMultigraph_OracleLib
import Theorems.hex_c4.hex_06.Thm_EFXMultigraph_observation_2_1
import Theorems.hex_c1.hex_7c.Thm_EFXMultigraph_lemma_5_4


set_option autoImplicit false

open Classical

namespace EFXMultigraph.ED

open EFXMultigraph

variable {n m : ℕ}


/-- The decision for one pair of agents: bundle `A` goes to `ra`, bundle `B` to `rb`. -/
structure PA (n m : ℕ) where
  A : Finset (Fin m)
  B : Finset (Fin m)
  ra : Fin n
  rb : Fin n

def isRes (res : Fin n → Fin n → Prop) (u : Fin n) : Prop := ∃ k, res k u

/-- Who receives `b_{x,h}` when the non-resented `x ≠ t` dumps on a child `h` of `t`
(rules (iii), (iv) of Lemma E.7). -/
noncomputable def rcv (Γ : Multigraph n m) (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (t s x : Fin n) : Fin n :=
  if x = s ∨ X x ∩ Γ.Eij x t = a x t then t else s

/-- The dumping rules of Lemma 8.2 for the ordered pair `(x, y)`. -/
noncomputable def rule (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (res : Fin n → Fin n → Prop) (t s : Fin n) (x y : Fin n) : PA n m :=
  if ¬ isRes res x ∧ ¬ isRes res y then
    if X x ∩ Γ.Eij x y = a x y then ⟨a x y, b x y, x, y⟩
    else if X x ∩ Γ.Eij x y = b y x then ⟨a y x, b y x, y, x⟩
    else if X y ∩ Γ.Eij x y = a y x then ⟨a y x, b y x, y, x⟩
    else ⟨a x y, b x y, x, y⟩
  else if ¬ isRes res x then
    if res x y then ⟨a y x, b y x, y, x⟩ else ⟨a x y, b x y, x, rcv Γ a X t s x⟩
  else if ¬ isRes res y then
    if res y x then ⟨a x y, b x y, x, y⟩ else ⟨a y x, b y x, y, rcv Γ a X t s y⟩
  else ⟨a x y, b x y, t, s⟩

noncomputable def pr (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (res : Fin n → Fin n → Prop) (t s : Fin n) (x y : Fin n) : PA n m :=
  if x < y then rule Γ a b X res t s x y else rule Γ a b X res t s y x

noncomputable def piece (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (res : Fin n → Fin n → Prop) (t s : Fin n) (l x y : Fin n) : Finset (Fin m) :=
  (if l = (pr Γ a b X res t s x y).ra then (pr Γ a b X res t s x y).A else ∅) ∪
    (if l = (pr Γ a b X res t s x y).rb then (pr Γ a b X res t s x y).B else ∅)

/-- The allocation after the dumping phase. -/
noncomputable def dump (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (res : Fin n → Fin n → Prop) (t s : Fin n) : Alloc n m := fun l =>
  ((Finset.univ : Finset (Fin n × Fin n)).filter (fun xy => xy.1 < xy.2)).biUnion
    (fun xy => piece Γ a b X res t s l xy.1 xy.2)

section Generic

variable (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
  (res : Fin n → Fin n → Prop) (t s : Fin n)

lemma pr_comm (x y : Fin n) (h : x ≠ y) : pr Γ a b X res t s x y = pr Γ a b X res t s y x := by
  unfold pr
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · simp [hxy, not_lt.2 hxy.le]
  · exact absurd hxy h
  · simp [hxy, not_lt.2 hxy.le]

lemma piece_comm (l x y : Fin n) (h : x ≠ y) :
    piece Γ a b X res t s l x y = piece Γ a b X res t s l y x := by
  unfold piece; rw [pr_comm Γ a b X res t s x y h]

lemma Eij_comm (x y : Fin n) : Γ.Eij x y = Γ.Eij y x := by
  unfold Multigraph.Eij; congr 1; ext g; rw [Sym2.eq_swap]

lemma Eij_self (x : Fin n) : Γ.Eij x x = ∅ := by
  unfold Multigraph.Eij
  ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  intro h; exact Γ.loopless g (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)

lemma Eij_disj (x y x' y' : Fin n) (h : s(x, y) ≠ s(x', y')) :
    Disjoint (Γ.Eij x y) (Γ.Eij x' y') := by
  rw [Finset.disjoint_left]
  intro g h1 h2
  simp only [Multigraph.Eij, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  exact h (h1 ▸ h2)

end Generic


section Shapes

variable (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
  (res : Fin n → Fin n → Prop) (t s : Fin n)

lemma pr_eq_or (x y : Fin n) :
    pr Γ a b X res t s x y = rule Γ a b X res t s x y ∨ pr Γ a b X res t s x y = rule Γ a b X res t s y x := by
  unfold pr; split_ifs <;> simp

lemma piece_of {x y : Fin n} {r : PA n m} (h : pr Γ a b X res t s x y = r) (l : Fin n) :
    piece Γ a b X res t s l x y = (if l = r.ra then r.A else ∅) ∪ (if l = r.rb then r.B else ∅) := by
  unfold piece; rw [h]

/-- rule (i): root `x` resents `y`. -/
lemma pr_root_kid {x y : Fin n} (hx : ¬ isRes res x) (hy : isRes res y) (hxy : res x y) :
    pr Γ a b X res t s x y = ⟨a y x, b y x, y, x⟩ := by
  rcases pr_eq_or Γ a b X res t s x y with h | h <;> rw [h] <;> unfold rule
  · simp [hx, hy, hxy]
  · simp [hx, hy, hxy]

/-- rule (iv): root `x`, resented `y` not resented by `x`. -/
lemma pr_root_other {x y : Fin n} (hx : ¬ isRes res x) (hy : isRes res y) (hxy : ¬ res x y) :
    pr Γ a b X res t s x y = ⟨a x y, b x y, x, rcv Γ a X t s x⟩ := by
  rcases pr_eq_or Γ a b X res t s x y with h | h <;> rw [h] <;> unfold rule
  · simp [hx, hy, hxy]
  · simp [hx, hy, hxy]

/-- rule (v): two children. -/
lemma pr_kids {x y : Fin n} (hx : isRes res x) (hy : isRes res y) :
    pr Γ a b X res t s x y = ⟨a x y, b x y, t, s⟩ ∨
    pr Γ a b X res t s x y = ⟨a y x, b y x, t, s⟩ := by
  rcases pr_eq_or Γ a b X res t s x y with h | h <;> rw [h] <;> unfold rule
  · left; simp [hx, hy]
  · right; simp [hx, hy]

/-- rule (i): two roots. -/
lemma pr_roots {x y : Fin n} (hx : ¬ isRes res x) (hy : ¬ isRes res y) :
    pr Γ a b X res t s x y = rule Γ a b X res t s x y ∨ pr Γ a b X res t s x y = rule Γ a b X res t s y x :=
  pr_eq_or Γ a b X res t s x y

lemma rule_roots {x y : Fin n} (hx : ¬ isRes res x) (hy : ¬ isRes res y) :
    rule Γ a b X res t s x y =
      if X x ∩ Γ.Eij x y = a x y then ⟨a x y, b x y, x, y⟩
      else if X x ∩ Γ.Eij x y = b y x then ⟨a y x, b y x, y, x⟩
      else if X y ∩ Γ.Eij x y = a y x then ⟨a y x, b y x, y, x⟩
      else ⟨a x y, b x y, x, y⟩ := by
  unfold rule; simp [hx, hy]

end Shapes




def pieceR (r : PA n m) (l : Fin n) : Finset (Fin m) :=
  (if l = r.ra then r.A else ∅) ∪ (if l = r.rb then r.B else ∅)

lemma pieceR_left {A B : Finset (Fin m)} {u w : Fin n} (h : u ≠ w) :
    pieceR ⟨A, B, u, w⟩ u = A := by simp [pieceR, h]

lemma pieceR_right {A B : Finset (Fin m)} {u w : Fin n} (h : u ≠ w) :
    pieceR ⟨A, B, u, w⟩ w = B := by simp [pieceR, h.symm]

lemma pieceR_other {A B : Finset (Fin m)} {u w l : Fin n} (hu : l ≠ u) (hw : l ≠ w) :
    pieceR ⟨A, B, u, w⟩ l = ∅ := by simp [pieceR, hu, hw]

section S

variable (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
  (res : Fin n → Fin n → Prop) (t s : Fin n)

lemma piece_eq (l x y : Fin n) : piece Γ a b X res t s l x y = pieceR (pr Γ a b X res t s x y) l := rfl

lemma rule_AB (x y : Fin n) :
    ((rule Γ a b X res t s x y).A = a x y ∧ (rule Γ a b X res t s x y).B = b x y) ∨
    ((rule Γ a b X res t s x y).A = a y x ∧ (rule Γ a b X res t s x y).B = b y x) := by
  unfold rule; split_ifs <;> simp

lemma pr_AB (x y : Fin n) :
    ((pr Γ a b X res t s x y).A = a x y ∧ (pr Γ a b X res t s x y).B = b x y) ∨
    ((pr Γ a b X res t s x y).A = a y x ∧ (pr Γ a b X res t s x y).B = b y x) := by
  rcases pr_eq_or Γ a b X res t s x y with h | h <;> rw [h]
  · exact rule_AB Γ a b X res t s x y
  · exact (rule_AB Γ a b X res t s y x).symm

/-- roots: the pair goes to `x` and `y`. -/
lemma S1_recv {x y : Fin n} (hx : ¬ isRes res x) (hy : ¬ isRes res y) (hxy : x ≠ y) :
    ((pr Γ a b X res t s x y).ra = x ∧ (pr Γ a b X res t s x y).rb = y) ∨
    ((pr Γ a b X res t s x y).ra = y ∧ (pr Γ a b X res t s x y).rb = x) := by
  rcases pr_roots Γ a b X res t s hx hy with h | h <;> rw [h]
  · rw [rule_roots Γ a b X res t s hx hy]; split_ifs <;> simp
  · rw [rule_roots Γ a b X res t s hy hx]; split_ifs <;> simp

lemma rule_keep {x y : Fin n} (hx : ¬ isRes res x) (hy : ¬ isRes res y) (hxy : x ≠ y)
    (hunit : ∀ i j, i ≠ j → X i ∩ Γ.Eij i j = a i j ∨ X i ∩ Γ.Eij i j = b j i ∨
      X i ∩ Γ.Eij i j = ∅)
    (hdis : Disjoint (X x) (X y)) (hcov : ∀ i j, a i j ∪ b i j = Γ.Eij i j) :
    X x ∩ Γ.Eij x y ⊆ pieceR (rule Γ a b X res t s x y) x ∧
    X y ∩ Γ.Eij x y ⊆ pieceR (rule Γ a b X res t s x y) y := by
  have hyx : y ≠ x := fun e => hxy e.symm
  have hE : Γ.Eij y x = Γ.Eij x y := Eij_comm Γ y x
  have cx : ∀ g, g ∈ X x → g ∈ X y → False := fun g h1 h2 =>
    Finset.disjoint_left.1 hdis h1 h2
  rw [rule_roots Γ a b X res t s hx hy]
  split_ifs with h1 h2 h3
  · rw [pieceR_left hxy, pieceR_right hxy]
    refine ⟨h1.le, ?_⟩
    intro g hg
    rw [Finset.mem_inter] at hg
    have : g ∈ a x y ∪ b x y := by rw [hcov]; exact hg.2
    rcases Finset.mem_union.1 this with h | h
    · rw [← h1] at h; exact (cx g (Finset.mem_inter.1 h).1 hg.1).elim
    · exact h
  · rw [pieceR_left hyx, pieceR_right hyx]
    refine ⟨h2.le, ?_⟩
    intro g hg
    rw [Finset.mem_inter] at hg
    have : g ∈ a y x ∪ b y x := by rw [hcov, hE]; exact hg.2
    rcases Finset.mem_union.1 this with h | h
    · exact h
    · rw [← h2] at h; exact (cx g (Finset.mem_inter.1 h).1 hg.1).elim
  · rw [pieceR_left hyx, pieceR_right hyx]
    refine ⟨?_, h3.le⟩
    intro g hg
    rw [Finset.mem_inter] at hg
    have : g ∈ a y x ∪ b y x := by rw [hcov, hE]; exact hg.2
    rcases Finset.mem_union.1 this with h | h
    · rw [← h3] at h; exact (cx g hg.1 (Finset.mem_inter.1 h).1).elim
    · exact h
  · rw [pieceR_left hxy, pieceR_right hxy]
    constructor
    · rcases hunit x y hxy with h | h | h
      · exact absurd h h1
      · exact absurd h h2
      · rw [h]; exact Finset.empty_subset _
    · rcases hunit y x hyx with h | h | h
      · rw [hE] at h; exact absurd h h3
      · rw [hE] at h; rw [h]
      · rw [hE] at h; rw [h]; exact Finset.empty_subset _

lemma S1_keep {x y : Fin n} (hx : ¬ isRes res x) (hy : ¬ isRes res y) (hxy : x ≠ y)
    (hunit : ∀ i j, i ≠ j → X i ∩ Γ.Eij i j = a i j ∨ X i ∩ Γ.Eij i j = b j i ∨
      X i ∩ Γ.Eij i j = ∅)
    (hdis : Disjoint (X x) (X y)) (hcov : ∀ i j, a i j ∪ b i j = Γ.Eij i j) :
    X x ∩ Γ.Eij x y ⊆ piece Γ a b X res t s x x y := by
  rw [piece_eq]
  rcases pr_eq_or Γ a b X res t s x y with h | h <;> rw [h]
  · exact (rule_keep Γ a b X res t s hx hy hxy hunit hdis hcov).1
  · rw [Eij_comm Γ x y]
    exact (rule_keep Γ a b X res t s hy hx (fun e => hxy e.symm) hunit hdis.symm hcov).2

/-- root `x` resents `y`. -/
lemma S2 {x y : Fin n} (hx : ¬ isRes res x) (hxy : res x y) :
    piece Γ a b X res t s y x y = a y x ∧ piece Γ a b X res t s x x y = b y x ∧
      ∀ l, l ≠ x → l ≠ y → piece Γ a b X res t s l x y = ∅ := by
  have hy : isRes res y := ⟨x, hxy⟩
  have hne : y ≠ x := fun e => hx (e ▸ hy)
  simp only [piece_eq, pr_root_kid Γ a b X res t s hx hy hxy]
  exact ⟨pieceR_left hne, pieceR_right hne, fun l h1 h2 => pieceR_other h2 h1⟩

/-- root `x`, `y` resented by another agent. -/
lemma S3 {x y : Fin n} (hx : ¬ isRes res x) (hy : isRes res y) (hxy : ¬ res x y)
    (hne : x ≠ rcv Γ a X t s x) :
    piece Γ a b X res t s x x y = a x y ∧ piece Γ a b X res t s (rcv Γ a X t s x) x y = b x y ∧
      ∀ l, l ≠ x → l ≠ rcv Γ a X t s x → piece Γ a b X res t s l x y = ∅ := by
  simp only [piece_eq, pr_root_other Γ a b X res t s hx hy hxy]
  exact ⟨pieceR_left hne, pieceR_right hne, fun l h1 h2 => pieceR_other h1 h2⟩

/-- two children. -/
lemma S4 {x y : Fin n} (hx : isRes res x) (hy : isRes res y) (hts : t ≠ s) :
    ((piece Γ a b X res t s t x y = a x y ∧ piece Γ a b X res t s s x y = b x y) ∨
      (piece Γ a b X res t s t x y = a y x ∧ piece Γ a b X res t s s x y = b y x)) ∧
      ∀ l, l ≠ t → l ≠ s → piece Γ a b X res t s l x y = ∅ := by
  rcases pr_kids Γ a b X res t s hx hy with h | h <;> simp only [piece_eq, h]
  · exact ⟨Or.inl ⟨pieceR_left hts, pieceR_right hts⟩, fun l h1 h2 => pieceR_other h1 h2⟩
  · exact ⟨Or.inr ⟨pieceR_left hts, pieceR_right hts⟩, fun l h1 h2 => pieceR_other h1 h2⟩

/-- the two receivers of a pair are distinct. -/
lemma pr_ne (hts : t ≠ s)
    (hrcv : ∀ x y, ¬ isRes res x → isRes res y → ¬ res x y → x ≠ rcv Γ a X t s x)
    {x y : Fin n} (hxy : x ≠ y) :
    (pr Γ a b X res t s x y).ra ≠ (pr Γ a b X res t s x y).rb := by
  have key : ∀ x y : Fin n, x ≠ y → ¬ isRes res x →
      (pr Γ a b X res t s x y).ra ≠ (pr Γ a b X res t s x y).rb := by
    intro x y hxy hx
    by_cases hy : isRes res y
    · by_cases hr : res x y
      · rw [pr_root_kid Γ a b X res t s hx hy hr]; exact fun e => hxy e.symm
      · rw [pr_root_other Γ a b X res t s hx hy hr]
        exact hrcv x y hx hy hr
    · rcases S1_recv Γ a b X res t s hx hy hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      · exact hxy
      · exact fun e => hxy e.symm
  by_cases hx : isRes res x
  · by_cases hy : isRes res y
    · rcases pr_kids Γ a b X res t s hx hy with h | h <;> rw [h] <;> exact hts
    · rw [pr_comm Γ a b X res t s x y hxy]; exact key y x (fun e => hxy e.symm) hy
  · exact key x y hxy hx

end S




lemma pieceR_disj {P : PA n m} (hne : P.ra ≠ P.rb) (hAB : Disjoint P.A P.B) {l l' : Fin n}
    (h : l ≠ l') : Disjoint (pieceR P l) (pieceR P l') := by
  unfold pieceR
  by_cases h1 : l = P.ra
  · subst h1
    have h3 : l' ≠ P.ra := fun e => h e.symm
    by_cases h4 : l' = P.rb
    · subst h4; simp [hne, hne.symm, hAB]
    · simp [h3, h4]
  · by_cases h2 : l = P.rb
    · subst h2
      have h4 : l' ≠ P.rb := fun e => h e.symm
      by_cases h3 : l' = P.ra
      · subst h3; simp [hne, hne.symm, hAB.symm]
      · simp [h3, h4]
    · simp [h1, h2]

lemma ends_rep (Γ : Multigraph n m) (g : Fin m) : ∃ x y, x ≠ y ∧ Γ.ends g = s(x, y) := by
  have : ∀ z : Sym2 (Fin n), ∃ x y, z = s(x, y) := by
    intro z
    induction z using Sym2.ind with
    | h x y => exact ⟨x, y, rfl⟩
  obtain ⟨x, y, h⟩ := this (Γ.ends g)
  refine ⟨x, y, ?_, h⟩
  intro e; subst e; exact Γ.loopless g (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)

lemma mem_Eij (Γ : Multigraph n m) {g : Fin m} {x y : Fin n} :
    g ∈ Γ.Eij x y ↔ Γ.ends g = s(x, y) := by
  simp [Multigraph.Eij]

lemma mem_E (Γ : Multigraph n m) {g : Fin m} {x : Fin n} :
    g ∈ Γ.E x ↔ x ∈ Γ.ends g := by
  simp [Multigraph.E]

lemma Eij_sub_E (Γ : Multigraph n m) (x y : Fin n) : Γ.Eij x y ⊆ Γ.E x := by
  intro g hg; rw [mem_Eij] at hg; rw [mem_E, hg]; exact Sym2.mem_mk_left x y

lemma E_eq_biUnion (Γ : Multigraph n m) (i : Fin n) :
    Γ.E i = (Finset.univ : Finset (Fin n)).biUnion (fun j => Γ.Eij i j) := by
  ext g
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · intro hg; rw [mem_E] at hg
    obtain ⟨j, hj⟩ := Sym2.mem_iff_exists.1 hg
    exact ⟨j, (mem_Eij Γ).2 hj⟩
  · rintro ⟨j, hj⟩; exact Eij_sub_E Γ i j hj

section D

variable (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
  (res : Fin n → Fin n → Prop) (t s : Fin n)

lemma pr_sub (hcov : ∀ i j, a i j ∪ b i j = Γ.Eij i j) (x y : Fin n) :
    (pr Γ a b X res t s x y).A ⊆ Γ.Eij x y ∧ (pr Γ a b X res t s x y).B ⊆ Γ.Eij x y := by
  rcases pr_AB Γ a b X res t s x y with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · rw [← hcov]; exact ⟨Finset.subset_union_left, Finset.subset_union_right⟩
  · rw [Eij_comm Γ x y, ← hcov]; exact ⟨Finset.subset_union_left, Finset.subset_union_right⟩

lemma piece_sub (hcov : ∀ i j, a i j ∪ b i j = Γ.Eij i j) (l x y : Fin n) :
    piece Γ a b X res t s l x y ⊆ Γ.Eij x y := by
  rw [piece_eq]; unfold pieceR
  obtain ⟨h1, h2⟩ := pr_sub Γ a b X res t s hcov x y
  apply Finset.union_subset
  · split_ifs
    · exact h1
    · exact Finset.empty_subset _
  · split_ifs
    · exact h2
    · exact Finset.empty_subset _

lemma piece_self (hcov : ∀ i j, a i j ∪ b i j = Γ.Eij i j) (l x : Fin n) :
    piece Γ a b X res t s l x x = ∅ := by
  have := piece_sub Γ a b X res t s hcov l x x
  rw [Eij_self] at this; exact Finset.subset_empty.1 this

lemma piece_sub_dump (hcov : ∀ i j, a i j ∪ b i j = Γ.Eij i j) (l x y : Fin n) :
    piece Γ a b X res t s l x y ⊆ dump Γ a b X res t s l := by
  intro g hg
  unfold dump
  rw [Finset.mem_biUnion]
  rcases lt_trichotomy x y with h | h | h
  · exact ⟨(x, y), by simp [h], hg⟩
  · subst h; rw [piece_self Γ a b X res t s hcov] at hg; simp at hg
  · refine ⟨(y, x), by simp [h], ?_⟩
    rw [piece_comm Γ a b X res t s l y x (ne_of_lt h)]; exact hg

lemma dump_inter_Eij (hcov : ∀ i j, a i j ∪ b i j = Γ.Eij i j) (l i j : Fin n) :
    dump Γ a b X res t s l ∩ Γ.Eij i j = piece Γ a b X res t s l i j := by
  apply Finset.Subset.antisymm
  · intro g hg
    rw [Finset.mem_inter] at hg
    obtain ⟨hd, he⟩ := hg
    unfold dump at hd
    rw [Finset.mem_biUnion] at hd
    obtain ⟨⟨x, y⟩, -, hp⟩ := hd
    have hs := piece_sub Γ a b X res t s hcov l x y hp
    rw [mem_Eij] at hs he
    rw [hs] at he
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hp
    · by_cases hxy : x = y
      · subst hxy; exact hp
      · rw [piece_comm Γ a b X res t s l y x (fun e => hxy e.symm)]; exact hp
  · exact Finset.subset_inter (piece_sub_dump Γ a b X res t s hcov l i j)
      (piece_sub Γ a b X res t s hcov l i j)

lemma dump_inter_E (hcov : ∀ i j, a i j ∪ b i j = Γ.Eij i j) (l i : Fin n) :
    dump Γ a b X res t s l ∩ Γ.E i =
      (Finset.univ : Finset (Fin n)).biUnion (fun j => piece Γ a b X res t s l i j) := by
  rw [E_eq_biUnion, Finset.inter_biUnion]
  congr 1; funext j
  exact dump_inter_Eij Γ a b X res t s hcov l i j

lemma dump_alloc (hts : t ≠ s)
    (hrcv : ∀ x y, ¬ isRes res x → isRes res y → ¬ res x y → x ≠ rcv Γ a X t s x)
    (hcov : ∀ i j, a i j ∪ b i j = Γ.Eij i j) (hdab : ∀ i j, Disjoint (a i j) (b i j)) :
    IsAllocation (dump Γ a b X res t s) := by
  intro l l' hll
  rw [Finset.disjoint_left]
  intro g h1 h2
  obtain ⟨x, y, hxy, he⟩ := ends_rep Γ g
  have hg : g ∈ Γ.Eij x y := (mem_Eij Γ).2 he
  have k1 : g ∈ piece Γ a b X res t s l x y := by
    rw [← dump_inter_Eij Γ a b X res t s hcov]; exact Finset.mem_inter.2 ⟨h1, hg⟩
  have k2 : g ∈ piece Γ a b X res t s l' x y := by
    rw [← dump_inter_Eij Γ a b X res t s hcov]; exact Finset.mem_inter.2 ⟨h2, hg⟩
  rw [piece_eq] at k1 k2
  have hAB : Disjoint (pr Γ a b X res t s x y).A (pr Γ a b X res t s x y).B := by
    rcases pr_AB Γ a b X res t s x y with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    · exact hdab x y
    · exact hdab y x
  exact Finset.disjoint_left.1
    (pieceR_disj (pr_ne Γ a b X res t s hts hrcv hxy) hAB hll) k1 k2

lemma dump_complete (hcov : ∀ i j, a i j ∪ b i j = Γ.Eij i j) :
    IsComplete (dump Γ a b X res t s) := by
  unfold IsComplete allocated
  apply Finset.eq_univ_of_forall
  intro g
  obtain ⟨x, y, -, he⟩ := ends_rep Γ g
  have hg : g ∈ Γ.Eij x y := (mem_Eij Γ).2 he
  have hAB : (pr Γ a b X res t s x y).A ∪ (pr Γ a b X res t s x y).B = Γ.Eij x y := by
    rcases pr_AB Γ a b X res t s x y with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    · exact hcov x y
    · rw [hcov, Eij_comm]
  rw [← hAB] at hg
  rw [Finset.mem_biUnion]
  rcases Finset.mem_union.1 hg with h | h
  · refine ⟨(pr Γ a b X res t s x y).ra, Finset.mem_univ _, piece_sub_dump Γ a b X res t s hcov _ x y ?_⟩
    rw [piece_eq]; unfold pieceR; simp [h]
  · refine ⟨(pr Γ a b X res t s x y).rb, Finset.mem_univ _, piece_sub_dump Γ a b X res t s hcov _ x y ?_⟩
    rw [piece_eq]; unfold pieceR; simp [h]

end D



end EFXMultigraph.ED


set_option autoImplicit false

open Classical

namespace EFXMultigraph.ED

open EFXMultigraph

variable {n m : ℕ}

lemma pieceR_ra {P : PA n m} (hne : P.ra ≠ P.rb) : pieceR P P.ra = P.A := by
  simp [pieceR, hne]

lemma pieceR_rb {P : PA n m} (hne : P.ra ≠ P.rb) : pieceR P P.rb = P.B := by
  simp [pieceR, hne.symm]

lemma pieceR_none {P : PA n m} {l : Fin n} (h1 : l ≠ P.ra) (h2 : l ≠ P.rb) : pieceR P l = ∅ := by
  simp [pieceR, h1, h2]

lemma pieceR_cases {P : PA n m} (hne : P.ra ≠ P.rb) (l : Fin n) :
    pieceR P l = ∅ ∨ pieceR P l = P.A ∨ pieceR P l = P.B := by
  by_cases h1 : l = P.ra
  · subst h1; exact Or.inr (Or.inl (pieceR_ra hne))
  · by_cases h2 : l = P.rb
    · subst h2; exact Or.inr (Or.inr (pieceR_rb hne))
    · exact Or.inl (pieceR_none h1 h2)

lemma pieceR_of_ra {P : PA n m} {l : Fin n} (h : P.ra = l) (hne : P.ra ≠ P.rb) :
    pieceR P l = P.A := by rw [← h]; exact pieceR_ra hne

lemma pieceR_of_rb {P : PA n m} {l : Fin n} (h : P.rb = l) (hne : P.ra ≠ P.rb) :
    pieceR P l = P.B := by rw [← h]; exact pieceR_rb hne

lemma pieceR_none' {P : PA n m} {l x y : Fin n} (h1 : P.ra = x) (h2 : P.rb = y) (hx : l ≠ x)
    (hy : l ≠ y) : pieceR P l = ∅ :=
  pieceR_none (by rw [h1]; exact hx) (by rw [h2]; exact hy)

lemma ne_of_root {res : Fin n → Fin n → Prop} {r q : Fin n} (hr : ¬ isRes res r)
    (hq : isRes res q) : q ≠ r := fun e => hr (e ▸ hq)

section R

variable {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m) (t s : Fin n)

/-- The structural facts about the allocation of Lemma E.7 used by the dumping phase. -/
structure EFacts : Prop where
  basic : IsBasic U X
  hh : ∀ u w z, Resents U X u w → ¬ Resents U X w z
  tres : ∀ x y, Resents U X x y → x = t
  tnr : ¬ IsResented U X t
  snr : ¬ IsResented U X s
  st : s ≠ t

variable {U X t s}

lemma EFacts.unit (F : EFacts U X t s) : ∀ i j, i ≠ j → X i ∩ I.graph.Eij i j = U.a i j ∨
    X i ∩ I.graph.Eij i j = U.b j i ∨ X i ∩ I.graph.Eij i j = ∅ := by
  intro i j hij
  exact (F.basic.2.1 i).1 j (fun e => hij e.symm)

lemma EFacts.alloc (F : EFacts U X t s) : IsAllocation X := F.basic.1.1

lemma EFacts.kid (F : EFacts U X t s) {q : Fin n} (hq : isRes (Resents U X) q) :
    Resents U X t q := by
  obtain ⟨k, hk⟩ := hq; rw [← F.tres k q hk]; exact hk

lemma EFacts.root (F : EFacts U X t s) {p q : Fin n} (h : Resents U X p q) :
    ¬ isRes (Resents U X) p := by
  rw [F.tres p q h]; exact F.tnr

lemma rcv_cases (x : Fin n) : rcv I.graph U.a X t s x = t ∨ rcv I.graph U.a X t s x = s := by
  unfold rcv; split_ifs <;> simp

lemma EFacts.rcv_nr (F : EFacts U X t s) (x : Fin n) :
    ¬ isRes (Resents U X) (rcv I.graph U.a X t s x) := by
  rcases rcv_cases (U := U) (X := X) (t := t) (s := s) x with h | h <;> rw [h]
  · exact F.tnr
  · exact F.snr

lemma EFacts.rcv_ne (F : EFacts U X t s) (x y : Fin n) (hx : ¬ isRes (Resents U X) x)
    (hy : isRes (Resents U X) y) (hxy : ¬ Resents U X x y) : x ≠ rcv I.graph U.a X t s x := by
  have hxt : x ≠ t := fun e => hxy (e ▸ F.kid hy)
  unfold rcv
  split_ifs with h
  · exact hxt
  · intro e; exact h (Or.inl e)

variable (t s)

/-- What a resented agent receives, root-side case. -/
lemma piece_res_aux (F : EFacts U X t s) {q x y : Fin n} (hq : isRes (Resents U X) q)
    (hx : ¬ isRes (Resents U X) x) (hxy : x ≠ y) :
    piece I.graph U.a U.b X (Resents U X) t s q x y ⊆ U.a q t := by
  have hqx : q ≠ x := ne_of_root hx hq
  by_cases hy : isRes (Resents U X) y
  · by_cases hr : Resents U X x y
    · obtain ⟨h1, -, h3⟩ := S2 I.graph U.a U.b X (Resents U X) t s hx hr
      by_cases hqy : q = y
      · subst hqy
        rw [h1, F.tres x q hr]
      · rw [h3 q hqx hqy]; exact Finset.empty_subset _
    · obtain ⟨-, -, h3⟩ := S3 I.graph U.a U.b X (Resents U X) t s hx hy hr (F.rcv_ne x y hx hy hr)
      rw [h3 q hqx (ne_of_root (F.rcv_nr x) hq)]; exact Finset.empty_subset _
  · rw [piece_eq]
    rcases S1_recv I.graph U.a U.b X (Resents U X) t s hx hy hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [pieceR_none' h1 h2 hqx (ne_of_root hy hq)]; exact Finset.empty_subset _
    · rw [pieceR_none' h1 h2 (ne_of_root hy hq) hqx]; exact Finset.empty_subset _

lemma piece_res_sub (F : EFacts U X t s) {q : Fin n} (hq : isRes (Resents U X) q) (x y : Fin n) :
    piece I.graph U.a U.b X (Resents U X) t s q x y ⊆ U.a q t := by
  by_cases hxy : x = y
  · subst hxy; rw [piece_self _ _ _ _ _ _ _ U.cover]; exact Finset.empty_subset _
  by_cases hx : isRes (Resents U X) x
  · by_cases hy : isRes (Resents U X) y
    · obtain ⟨-, h⟩ := S4 I.graph U.a U.b X (Resents U X) t s hx hy (fun e => F.st e.symm)
      rw [h q (ne_of_root F.tnr hq) (ne_of_root F.snr hq)]
      exact Finset.empty_subset _
    · rw [piece_comm _ _ _ _ _ _ _ q x y hxy]
      exact piece_res_aux t s F hq hy (fun e => hxy e.symm)
  · exact piece_res_aux t s F hq hx hxy

lemma dump_res (F : EFacts U X t s) {q : Fin n} (hq : IsResented U X q) :
    dump I.graph U.a U.b X (Resents U X) t s q = X q := by
  have hq' : isRes (Resents U X) q := hq
  rw [F.basic.2.2.2 _ _ (F.kid hq')]
  apply Finset.Subset.antisymm
  · intro g hg
    unfold dump at hg
    rw [Finset.mem_biUnion] at hg
    obtain ⟨⟨x, y⟩, -, h⟩ := hg
    exact piece_res_sub t s F hq' x y h
  · have h := (S2 I.graph U.a U.b X (Resents U X) t s F.tnr (F.kid hq')).1
    rw [← h]; exact piece_sub_dump _ _ _ _ _ _ _ U.cover _ _ _

/-- Keep property for roots. -/
lemma keep (F : EFacts U X t s) {p q : Fin n} (hp : ¬ isRes (Resents U X) p)
    (hq : ¬ isRes (Resents U X) q) (hpq : p ≠ q) :
    X p ∩ I.graph.Eij p q ⊆ dump I.graph U.a U.b X (Resents U X) t s p :=
  (S1_keep I.graph U.a U.b X (Resents U X) t s hp hq hpq F.unit (F.alloc hpq) U.cover).trans
    (piece_sub_dump _ _ _ _ _ _ _ U.cover _ _ _)

lemma a_sub (i j : Fin n) : U.a i j ⊆ I.graph.Eij i j := by
  rw [← U.cover]; exact Finset.subset_union_left

lemma b_sub (i j : Fin n) : U.b i j ⊆ I.graph.Eij i j := by
  rw [← U.cover]; exact Finset.subset_union_right

lemma a_self (i : Fin n) : U.a i i = ∅ := by
  have := a_sub (U := U) i i; rw [Eij_self] at this; exact Finset.subset_empty.1 this

lemma EFacts.hrcv (F : EFacts U X t s) : ∀ x y, ¬ isRes (Resents U X) x → isRes (Resents U X) y →
    ¬ Resents U X x y → x ≠ rcv I.graph U.a X t s x := fun x y hx hy hxy => F.rcv_ne x y hx hy hxy

theorem dumpStructure (F : EFacts U X t s) :
    DumpingStructure U X (dump I.graph U.a U.b X (Resents U X) t s) ∅ := by
  set X' := dump I.graph U.a U.b X (Resents U X) t s with hX'
  have hne : ∀ x y, x ≠ y → (pr I.graph U.a U.b X (Resents U X) t s x y).ra ≠
      (pr I.graph U.a U.b X (Resents U X) t s x y).rb := fun x y h =>
    pr_ne _ _ _ _ _ _ _ (fun e => F.st e.symm) F.hrcv h
  refine ⟨dump_alloc _ _ _ _ _ _ _ (fun e => F.st e.symm) F.hrcv U.cover U.disjoint,
    dump_complete _ _ _ _ _ _ _ U.cover, by simp, ?_, by simp, ?_, ?_, ?_, ?_⟩
  · -- clause 1
    intro p r hpr hp hr
    refine ⟨_, _, pr_AB I.graph U.a U.b X (Resents U X) t s p r, ?_⟩
    unfold Holds
    rw [hX', dump_inter_Eij _ _ _ _ _ _ _ U.cover, dump_inter_Eij _ _ _ _ _ _ _ U.cover,
      piece_comm _ _ _ _ _ _ _ r r p (fun e => hpr e.symm), piece_eq, piece_eq]
    rcases S1_recv I.graph U.a U.b X (Resents U X) t s hp hr hpr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨pieceR_of_ra h1 (hne p r hpr), pieceR_of_rb h2 (hne p r hpr)⟩
    · right; exact ⟨pieceR_of_rb h2 (hne p r hpr), pieceR_of_ra h1 (hne p r hpr)⟩
  · -- clause 3
    intro p hp
    have hp' : ¬ isRes (Resents U X) p := hp
    have hmain : ∀ q, q ≠ p → ¬ isRes (Resents U X) q →
        X p ∩ I.graph.Eij p q ⊆ X' p := fun q hqp hq => keep t s F hp' hq (fun e => hqp e.symm)
    refine ⟨?_, ?_, ?_⟩
    · intro q hsub
      by_cases hqp : q = p
      · subst hqp; rw [a_self]; exact Finset.empty_subset _
      by_cases hq : isRes (Resents U X) q
      · by_cases hr : Resents U X p q
        · exfalso
          have := I.mono p _ _ hsub
          exact absurd hr.2 (not_lt.2 this)
        · have := (S3 I.graph U.a U.b X (Resents U X) t s hp' hq hr (F.rcv_ne p q hp' hq hr)).1
          rw [hX', ← this]; exact piece_sub_dump _ _ _ _ _ _ _ U.cover _ _ _
      · exact (Finset.subset_inter hsub (a_sub p q)).trans (hmain q hqp hq)
    · intro q hsub
      by_cases hqp : q = p
      · subst hqp; left; rw [a_self]; exact Finset.empty_subset _
      by_cases hq : isRes (Resents U X) q
      · by_cases hr : Resents U X p q
        · right
          have := (S2 I.graph U.a U.b X (Resents U X) t s hp' hr).2.1
          rw [hX', ← this]; exact piece_sub_dump _ _ _ _ _ _ _ U.cover _ _ _
        · left
          have := (S3 I.graph U.a U.b X (Resents U X) t s hp' hq hr (F.rcv_ne p q hp' hq hr)).1
          rw [hX', ← this]; exact piece_sub_dump _ _ _ _ _ _ _ U.cover _ _ _
      · right
        have hb : U.b q p ⊆ I.graph.Eij p q := by rw [Eij_comm]; exact b_sub q p
        exact (Finset.subset_inter hsub hb).trans (hmain q hqp hq)
    · intro q hq
      have hq' : isRes (Resents U X) q := hq
      refine ⟨fun hr => ?_, fun r hr hrp => ?_⟩
      · unfold Holds
        rw [hX', dump_inter_Eij _ _ _ _ _ _ _ U.cover]
        exact (S2 I.graph U.a U.b X (Resents U X) t s hp' hr).2.1
      · have hpq : ¬ Resents U X p q := fun h => hrp (by rw [F.tres r q hr, F.tres p q h])
        unfold Holds
        rw [hX', dump_inter_Eij _ _ _ _ _ _ _ U.cover]
        exact (S3 I.graph U.a U.b X (Resents U X) t s hp' hq' hpq (F.rcv_ne p q hp' hq' hpq)).1
  · -- clause 4
    intro i j hij
    refine ⟨_, _, pr_AB I.graph U.a U.b X (Resents U X) t s i j, fun l => ?_⟩
    rw [hX', dump_inter_Eij _ _ _ _ _ _ _ U.cover, piece_eq]
    exact pieceR_cases (hne i j hij) l
  · -- unallocated goods go to roots
    intro g hg l hl hres
    rw [hX', dump_res t s F hres] at hl
    exact hg (by unfold allocated; exact Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, hl⟩)
  · -- clause 5
    intro q hq; exact dump_res t s F hq

end R

end EFXMultigraph.ED


set_option autoImplicit false

open Classical

namespace EFXMultigraph.ED

open EFXMultigraph

variable {n m : ℕ}

section V

variable {I : MultigraphInstance n m} {U : UnitBundles I} {X : Alloc n m}

lemma vle_a (i j : Fin n) (B : Finset (Fin m))
    (hB : B = U.a i j ∨ B = U.b i j ∨ B = U.a j i ∨ B = U.b j i ∨ B = ∅) :
    I.v i B ≤ I.v i (U.a i j) := by
  rcases hB with rfl | rfl | rfl | rfl | rfl
  · exact le_refl _
  · exact U.a_ge_b i j
  · exact (le_max_left _ _).trans (U.balanced i j).1
  · exact (le_max_right _ _).trans (U.balanced i j).1
  · exact I.mono i _ _ (Finset.empty_subset _)

lemma block (hI : I.Cancelable) (i : Fin n) (J : Finset (Fin n)) (E S T : Fin n → Finset (Fin m))
    (hS : ∀ j ∈ J, S j ⊆ E j) (hT : ∀ j ∈ J, T j ⊆ E j)
    (hE : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → Disjoint (E j) (E j'))
    (hle : ∀ j ∈ J, I.v i (S j) ≤ I.v i (T j)) :
    I.v i (J.biUnion S) ≤ I.v i (J.biUnion T) := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert j J hj ih =>
    rw [Finset.biUnion_insert, Finset.biUnion_insert]
    have ih' := ih (fun x hx => hS x (Finset.mem_insert_of_mem hx))
      (fun x hx => hT x (Finset.mem_insert_of_mem hx))
      (fun x hx y hy h => hE x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) h)
      (fun x hx => hle x (Finset.mem_insert_of_mem hx))
    apply observation_2_1 I.toFairDivisionInstance i (hI i) _ _ _ _
      (hle j (Finset.mem_insert_self _ _)) ih'
    have h1 : S j ∪ T j ⊆ E j :=
      Finset.union_subset (hS j (Finset.mem_insert_self _ _)) (hT j (Finset.mem_insert_self _ _))
    have h2 : J.biUnion S ∪ J.biUnion T ⊆ J.biUnion E := by
      apply Finset.union_subset
      · intro g hg; rw [Finset.mem_biUnion] at hg ⊢; obtain ⟨x, hx, hg⟩ := hg
        exact ⟨x, hx, (hS x (Finset.mem_insert_of_mem hx)) hg⟩
      · intro g hg; rw [Finset.mem_biUnion] at hg ⊢; obtain ⟨x, hx, hg⟩ := hg
        exact ⟨x, hx, (hT x (Finset.mem_insert_of_mem hx)) hg⟩
    have h3 : Disjoint (E j) (J.biUnion E) := by
      rw [Finset.disjoint_biUnion_right]
      intro x hx
      exact hE j (Finset.mem_insert_self _ _) x (Finset.mem_insert_of_mem hx)
        (fun e => hj (e ▸ hx))
    exact (h3.mono h1 h2)

end V

section W

variable {I : MultigraphInstance n m} {U : UnitBundles I} {X : Alloc n m} (t s : Fin n)

lemma envy_bound (hI : I.Cancelable) {i p : Fin n} (T : Fin n → Finset (Fin m))
    (Z : Finset (Fin m)) (hT : ∀ j, T j ⊆ I.graph.Eij i j) (hTZ : ∀ j, T j ⊆ Z)
    (hle : ∀ j, I.v i (piece I.graph U.a U.b X (Resents U X) t s p i j) ≤ I.v i (T j)) :
    I.v i (dump I.graph U.a U.b X (Resents U X) t s p) ≤ I.v i Z := by
  rw [I.supported i, dump_inter_E _ _ _ _ _ _ _ U.cover]
  refine le_trans (block hI i Finset.univ (fun j => I.graph.Eij i j) _ T
    (fun j _ => piece_sub _ _ _ _ _ _ _ U.cover _ _ _) (fun j _ => hT j) ?_ (fun j _ => hle j)) ?_
  · intro j _ j' _ h; apply Eij_disj; intro e; exact h (Sym2.congr_right.1 e)
  · apply I.mono; intro g hg; rw [Finset.mem_biUnion] at hg
    obtain ⟨j, -, hj⟩ := hg; exact hTZ j hj

lemma piece_le_a (F : EFacts U X t s) (l i j : Fin n) :
    I.v i (piece I.graph U.a U.b X (Resents U X) t s l i j) ≤ I.v i (U.a i j) := by
  by_cases hij : i = j
  · subst hij; rw [piece_self _ _ _ _ _ _ _ U.cover]
    exact vle_a i i ∅ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  rw [piece_eq]
  have hne := pr_ne I.graph U.a U.b X (Resents U X) t s (fun e => F.st e.symm) F.hrcv hij
  rcases pieceR_cases hne l with h | h | h <;> rw [h]
  · exact vle_a i j ∅ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · rcases pr_AB I.graph U.a U.b X (Resents U X) t s i j with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;>
      exact vle_a i j _ (by simp)
  · rcases pr_AB I.graph U.a U.b X (Resents U X) t s i j with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1] <;>
      exact vle_a i j _ (by simp)

/-- Pieces of a root `j` in the goods of another root `i`. -/
lemma piece_rr (F : EFacts U X t s) {i j j' : Fin n} (hi : ¬ isRes (Resents U X) i)
    (hj : ¬ isRes (Resents U X) j) (hij : i ≠ j) (hjj : j' ≠ j) :
    piece I.graph U.a U.b X (Resents U X) t s j i j' =
      if isRes (Resents U X) j' ∧ ¬ Resents U X i j' ∧ j = rcv I.graph U.a X t s i then U.b i j'
      else ∅ := by
  by_cases hj'i : j' = i
  · subst hj'i
    rw [piece_self _ _ _ _ _ _ _ U.cover, if_neg (fun h => hi h.1)]
  by_cases hj' : isRes (Resents U X) j'
  · by_cases hr : Resents U X i j'
    · rw [if_neg (fun h => h.2.1 hr)]
      exact (S2 I.graph U.a U.b X (Resents U X) t s hi hr).2.2 j (fun e => hij e.symm) hjj.symm
    · obtain ⟨-, h2, h3⟩ := S3 I.graph U.a U.b X (Resents U X) t s hi hj' hr (F.rcv_ne i j' hi hj' hr)
      by_cases hc : j = rcv I.graph U.a X t s i
      · rw [if_pos ⟨hj', hr, hc⟩, hc, h2]
      · rw [if_neg (fun h => hc h.2.2)]
        exact h3 j (fun e => hij e.symm) hc
  · rw [if_neg (fun h => hj' h.1), piece_eq]
    rcases S1_recv I.graph U.a U.b X (Resents U X) t s hi hj' (fun e => hj'i e.symm) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact pieceR_none' h1 h2 (fun e => hij e.symm) hjj.symm
    · exact pieceR_none' h1 h2 hjj.symm (fun e => hij e.symm)

/-- What `s` receives from the goods of a child `h`. -/
lemma piece_kid_s (F : EFacts U X t s) {h j' : Fin n} (hh : isRes (Resents U X) h) (hj'h : j' ≠ h)
    (hj's : j' ≠ s) :
    piece I.graph U.a U.b X (Resents U X) t s s h j' = ∅ ∨
      piece I.graph U.a U.b X (Resents U X) t s s h j' = U.b j' h ∨
      piece I.graph U.a U.b X (Resents U X) t s s h j' = U.b h j' := by
  by_cases hj' : isRes (Resents U X) j'
  · rcases (S4 I.graph U.a U.b X (Resents U X) t s hh hj' (fun e => F.st e.symm)).1 with
      ⟨-, h2⟩ | ⟨-, h2⟩
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl h2)
  · rw [piece_comm _ _ _ _ _ _ _ s h j' (Ne.symm hj'h)]
    by_cases hr : Resents U X j' h
    · left
      exact (S2 I.graph U.a U.b X (Resents U X) t s hj' hr).2.2 s (Ne.symm hj's)
        (ne_of_root F.snr hh).symm
    · obtain ⟨-, h2, h3⟩ := S3 I.graph U.a U.b X (Resents U X) t s hj' hh hr (F.rcv_ne j' h hj' hh hr)
      by_cases hc : s = rcv I.graph U.a X t s j'
      · right; left; rw [← hc] at h2; exact h2
      · left; exact h3 s (Ne.symm hj's) hc

/-- A root `j ∉ {t, s}` receives nothing from the goods of a child `h` outside `E_{h,j}`. -/
lemma piece_kid_j (F : EFacts U X t s) {h j j' : Fin n} (hh : isRes (Resents U X) h)
    (hj : ¬ isRes (Resents U X) j) (hjt : j ≠ t) (hjs : j ≠ s) (hjj : j' ≠ j) :
    piece I.graph U.a U.b X (Resents U X) t s j h j' = ∅ := by
  by_cases hj'h : j' = h
  · subst hj'h; exact piece_self _ _ _ _ _ _ _ U.cover _ _
  by_cases hj' : isRes (Resents U X) j'
  · exact (S4 I.graph U.a U.b X (Resents U X) t s hh hj' (fun e => F.st e.symm)).2 j hjt hjs
  · rw [piece_comm _ _ _ _ _ _ _ j h j' (Ne.symm hj'h)]
    by_cases hr : Resents U X j' h
    · exact (S2 I.graph U.a U.b X (Resents U X) t s hj' hr).2.2 j (Ne.symm hjj)
        (ne_of_root hj hh).symm
    · obtain ⟨-, -, h3⟩ := S3 I.graph U.a U.b X (Resents U X) t s hj' hh hr (F.rcv_ne j' h hj' hh hr)
      apply h3 j (Ne.symm hjj)
      rcases rcv_cases (U := U) (X := X) (t := t) (s := s) j' with e | e <;> rw [e]
      · exact hjt
      · exact hjs

end W

section A

variable {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m)

/-- The `E_{h,u}`-component of `A_h(X)` (when `X_h ∩ E_{h,u} = ∅`). -/
noncomputable def Acomp (h u : Fin n) : Finset (Fin m) :=
  if (X u ∩ I.graph.Eij h u).Nonempty then I.graph.Eij h u \ X u else U.a h u

variable {U X}

lemma Acomp_sub_E (h u : Fin n) : Acomp U X h u ⊆ I.graph.Eij h u := by
  unfold Acomp; split_ifs
  · exact Finset.sdiff_subset
  · exact a_sub h u

lemma Acomp_sub_Aset {h u : Fin n} (hu : u ≠ h) (hX : X h ∩ I.graph.Eij h u = ∅) :
    Acomp U X h u ⊆ Aset U X h := by
  unfold Acomp Aset
  split_ifs with hn
  · intro g hg
    apply Finset.mem_union_right
    rw [Finset.mem_biUnion]
    exact ⟨u, by simp [hu, hX, hn], hg⟩
  · intro g hg
    apply Finset.mem_union_left
    rw [Finset.mem_biUnion]
    refine ⟨u, ?_, hg⟩
    rw [Finset.not_nonempty_iff_eq_empty] at hn
    simp [hu, hX, hn]

lemma Acomp_bound {h u : Fin n} (hu : u ≠ h)
    (hunit : X u ∩ I.graph.Eij u h = U.a u h ∨ X u ∩ I.graph.Eij u h = U.b h u ∨
      X u ∩ I.graph.Eij u h = ∅) :
    I.v h (U.b u h) ≤ I.v h (Acomp U X h u) ∧ I.v h (U.b h u) ≤ I.v h (Acomp U X h u) := by
  have hbal := U.balanced h u
  have k1 : I.v h (U.b u h) ≤ I.v h (U.a h u) := (le_max_right _ _).trans hbal.1
  have k2 : I.v h (U.b h u) ≤ I.v h (U.a h u) := U.a_ge_b h u
  have hE : I.graph.Eij h u = I.graph.Eij u h := Eij_comm _ h u
  unfold Acomp
  split_ifs with hn
  · have hsd : I.graph.Eij h u \ X u = I.graph.Eij h u \ (X u ∩ I.graph.Eij h u) := by
      rw [Finset.inter_comm, Finset.sdiff_inter_self_left]
    rw [hsd]
    rw [hE] at hn ⊢
    rcases hunit with e | e | e
    · rw [e, ← U.cover u h, Finset.union_sdiff_cancel_left (U.disjoint u h)]
      exact ⟨le_refl _, hbal.2.trans (min_le_right _ _)⟩
    · rw [e, ← hE, ← U.cover h u, Finset.union_sdiff_cancel_right (U.disjoint h u)]
      exact ⟨k1, k2⟩
    · rw [e] at hn; simp at hn
  · exact ⟨k1, k2⟩

end A

end EFXMultigraph.ED


set_option autoImplicit false

open Classical

namespace EFXMultigraph.ED

open EFXMultigraph

variable {n m : ℕ}

section E

variable {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m) (t s : Fin n)

/-- The hypotheses of Lemma E.7 for the agents `t` (the root) and `s`. -/
def E7Hyp : Prop :=
  IsHeightOne U X ∧ (∀ x y, Resents U X x y → x = t) ∧
    ¬ IsResented U X s ∧ s ≠ t ∧
    (∀ h, IsResented U X h →
      I.v h (U.b h t ∪ Aset U X h) ≤ I.v h (X h) ∧
        I.v h (U.a h s ∪ (Aset U X h \ I.graph.Eij h s)) ≤ I.v h (X h)) ∧
    I.v s (U.a s t ∪ Dset U X s) ≤ I.v s (X s) ∧
    (∀ i, ¬ IsResented U X i → i ≠ s → i ≠ t →
      Holds I.graph X i t (U.a i t) ∨ Holds I.graph X i s (U.a i s))

variable {U X t s}

lemma E7Hyp.facts (hE : E7Hyp U X t s) : EFacts U X t s := by
  obtain ⟨hh, htr, hs, hst, -, -, -⟩ := hE
  refine ⟨hh.1, hh.2, htr, ?_, hs, hst⟩
  rintro ⟨k, hk⟩; exact hk.1 (htr k t hk)

lemma E7Hyp.props (hE : E7Hyp U X t s) : DumpingProperties U X := by
  obtain ⟨hh, htr, -, -, h1, -, -⟩ := hE
  refine ⟨hh, fun p q h => ⟨hh.1.2.2.2 p q h, ?_⟩⟩
  rw [htr p q h]
  exact (h1 q ⟨p, h⟩).1

lemma mem_Dset {j i : Fin n} (hj : IsResented U X j) : U.b j i ⊆ Dset U X i := by
  intro g hg; unfold Dset; rw [Finset.mem_biUnion]
  exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, hg⟩

lemma vmono_empty (i : Fin n) (B : Finset (Fin m)) : I.v i ∅ ≤ I.v i B :=
  I.mono i _ _ (Finset.empty_subset _)

/-- A resented agent `h` does not envy a root `j ∉ {s, t}`. -/
lemma noEnvy_hj (hI : I.Cancelable) (hE : E7Hyp U X t s) {h j : Fin n} (hh : IsResented U X h)
    (hj : ¬ IsResented U X j) (hjt : j ≠ t) (hjs : j ≠ s) :
    I.v h (dump I.graph U.a U.b X (Resents U X) t s j) ≤
      I.v h (dump I.graph U.a U.b X (Resents U X) t s h) := by
  have F := hE.facts
  have hh' : isRes (Resents U X) h := hh
  have hj' : ¬ isRes (Resents U X) j := hj
  have hkid : Resents U X t h := F.kid hh'
  rw [dump_res t s F hh]
  have hhj : h ≠ j := ne_of_root hj' hh'
  have hr : ¬ Resents U X j h := fun r => hjt (F.tres j h r)
  have hpj : piece I.graph U.a U.b X (Resents U X) t s j h j = U.a j h := by
    rw [piece_comm _ _ _ _ _ _ _ j h j hhj]
    exact (S3 I.graph U.a U.b X (Resents U X) t s hj' hh' hr (F.rcv_ne j h hj' hh' hr)).1
  refine le_trans (envy_bound t s hI (fun j' => if j' = j then U.a j h else ∅) (U.a j h)
    ?_ ?_ ?_) ?_
  · intro j'; split_ifs with e
    · rw [e, Eij_comm]; exact a_sub j h
    · exact Finset.empty_subset _
  · intro j'; split_ifs
    · exact le_refl _
    · exact Finset.empty_subset _
  · intro j'
    by_cases e : j' = j
    · rw [if_pos e, e, hpj]
    · rw [if_neg e, piece_kid_j t s F hh' hj' hjt hjs e]
  · refine (vle_a h j _ (Or.inr (Or.inr (Or.inl rfl)))).trans ?_
    exact le_of_not_gt fun hlt => F.hh t h j hkid ⟨hhj, hlt⟩

/-- A resented agent `h` does not envy `s`. -/
lemma noEnvy_hs (hI : I.Cancelable) (hE : E7Hyp U X t s) {h : Fin n} (hh : IsResented U X h) :
    I.v h (dump I.graph U.a U.b X (Resents U X) t s s) ≤
      I.v h (dump I.graph U.a U.b X (Resents U X) t s h) := by
  have F := hE.facts
  have hH1 := (hE.2.2.2.2.1 h hh).2
  have hh' : isRes (Resents U X) h := hh
  have hkid : Resents U X t h := F.kid hh'
  rw [dump_res t s F hh]
  have hXh : X h = U.a h t := F.basic.2.2.2 t h hkid
  have hht : h ≠ t := ne_of_root F.tnr hh'
  have hhs : h ≠ s := ne_of_root F.snr hh'
  refine le_trans (envy_bound t s hI (fun j' => if j' = s then U.a h s else
      if j' = t ∨ j' = h then ∅ else Acomp U X h j')
    (U.a h s ∪ (Aset U X h \ I.graph.Eij h s)) ?_ ?_ ?_) hH1
  · intro j'; split_ifs with e1 e2
    · rw [e1]; exact a_sub h s
    · exact Finset.empty_subset _
    · exact Acomp_sub_E h j'
  · intro j'; split_ifs with e1 e2
    · exact Finset.subset_union_left
    · exact Finset.empty_subset _
    · push Not at e2
      apply Finset.subset_union_right.trans'
      intro g hg
      rw [Finset.mem_sdiff]
      refine ⟨Acomp_sub_Aset e2.2 ?_ hg, ?_⟩
      · rw [hXh, Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rw [Finset.mem_inter] at hx
        exact Finset.disjoint_left.1 (Eij_disj I.graph h t h j'
          (fun e => e2.1 (Sym2.congr_right.1 e).symm)) (a_sub h t hx.1) hx.2
      · intro hs'
        exact Finset.disjoint_left.1 (Eij_disj I.graph h j' h s
          (fun e => e1 (Sym2.congr_right.1 e))) (Acomp_sub_E h j' hg) hs'
  · intro j'
    by_cases e1 : j' = s
    · rw [if_pos e1, e1]; exact piece_le_a t s F s h s
    rw [if_neg e1]
    by_cases e2 : j' = t ∨ j' = h
    · rw [if_pos e2]
      rcases e2 with e2 | e2
      · rw [e2, piece_comm _ _ _ _ _ _ _ s h t hht,
          (S2 I.graph U.a U.b X (Resents U X) t s F.tnr hkid).2.2 s F.st hhs.symm]
      · rw [e2, piece_self _ _ _ _ _ _ _ U.cover]
    · rw [if_neg e2]
      push Not at e2
      have hb := Acomp_bound (U := U) (X := X) e2.2 (F.unit j' h e2.2)
      rcases piece_kid_s t s F hh' e2.2 e1 with k | k | k <;> rw [k]
      · exact vmono_empty h _
      · exact hb.1
      · exact hb.2

/-- Two roots: `i` does not envy `j`. -/
lemma noEnvy_nn (hI : I.Cancelable) (hE : E7Hyp U X t s) {i j : Fin n}
    (hi : ¬ IsResented U X i) (hj : ¬ IsResented U X j) (hij : i ≠ j) :
    I.v i (dump I.graph U.a U.b X (Resents U X) t s j) ≤
      I.v i (dump I.graph U.a U.b X (Resents U X) t s i) := by
  have F := hE.facts
  have L := lemma_5_4 I hI U X _ ∅ hE.props (dumpStructure t s F)
  have hi' : ¬ isRes (Resents U X) i := hi
  have hj' : ¬ isRes (Resents U X) j := hj
  have hXij : I.v i (U.a i j) ≤ I.v i (X i) := le_of_not_gt fun hlt => hj ⟨i, hij, hlt⟩
  by_cases hc : i ≠ t ∧ j = rcv I.graph U.a X t s i
  · by_cases his : i = s
    · -- `i = s`, `j = t`
      have hjt : j = t := by rw [hc.2]; unfold rcv; rw [if_pos (Or.inl his)]
      have hH2 := hE.2.2.2.2.2.1
      rw [← his, ← hjt] at hH2
      refine le_trans (envy_bound t s hI (fun j' => if j' = j then U.a i j else
          if isRes (Resents U X) j' then U.b j' i else ∅) (U.a i j ∪ Dset U X i) ?_ ?_ ?_)
        (hH2.trans (L.1 i))
      · intro j'; split_ifs with e1 e2
        · rw [e1]; exact a_sub i j
        · rw [Eij_comm]; exact b_sub j' i
        · exact Finset.empty_subset _
      · intro j'; split_ifs with e1 e2
        · exact Finset.subset_union_left
        · exact (mem_Dset e2).trans Finset.subset_union_right
        · exact Finset.empty_subset _
      · intro j'
        by_cases e1 : j' = j
        · rw [if_pos e1, e1]; exact piece_le_a t s F j i j
        rw [if_neg e1, piece_rr t s F hi' hj' hij e1]
        split_ifs with e2 e3
        · exact (U.balanced i j').2.trans (min_le_right _ _)
        · exact absurd e2.1 e3
        · exact vmono_empty i _
        · exact vmono_empty i _
    · -- `i ∉ {s, t}`: `X_i ∩ E_{i,j} = a_{i,j}`
      have hHold : X i ∩ I.graph.Eij i j = U.a i j := by
        rw [hc.2]
        unfold rcv
        by_cases hX : X i ∩ I.graph.Eij i t = U.a i t
        · rw [if_pos (Or.inr hX)]; exact hX
        · rw [if_neg (fun h => h.elim his hX)]
          rcases hE.2.2.2.2.2.2 i hi his hc.1 with h | h
          · exact absurd h hX
          · exact h
      have hkeep : U.a i j ⊆ dump I.graph U.a U.b X (Resents U X) t s i := by
        rw [← hHold]; exact keep t s F hi' hj' hij
      have hpb : piece I.graph U.a U.b X (Resents U X) t s j i j ⊆ U.b i j := by
        intro g hg
        have hgE := piece_sub _ _ _ _ _ _ _ U.cover _ _ _ hg
        have hgj := piece_sub_dump _ _ _ _ _ _ _ U.cover _ _ _ hg
        rw [← U.cover] at hgE
        rcases Finset.mem_union.1 hgE with h | h
        · exact absurd (hkeep h) (Finset.disjoint_right.1
            ((dumpStructure t s F).1 hij) hgj)
        · exact h
      refine envy_bound t s hI (fun j' => if j' = j then U.a i j else
          if isRes (Resents U X) j' then U.a i j' else ∅) _ ?_ ?_ ?_
      · intro j'; split_ifs with e1 e2
        · rw [e1]; exact a_sub i j
        · exact a_sub i j'
        · exact Finset.empty_subset _
      · intro j'; split_ifs with e1 e2
        · exact hkeep
        · have hr : ¬ Resents U X i j' := fun r => hc.1 (F.tres i j' r)
          rw [← (S3 I.graph U.a U.b X (Resents U X) t s hi' e2 hr (F.rcv_ne i j' hi' e2 hr)).1]
          exact piece_sub_dump _ _ _ _ _ _ _ U.cover _ _ _
        · exact Finset.empty_subset _
      · intro j'
        by_cases e1 : j' = j
        · rw [if_pos e1, e1]
          exact (I.mono i _ _ hpb).trans (U.a_ge_b i j)
        rw [if_neg e1, piece_rr t s F hi' hj' hij e1]
        split_ifs with e2 e3
        · exact U.a_ge_b i j'
        · exact absurd e2.1 e3
        · exact vmono_empty i _
        · exact vmono_empty i _
  · refine le_trans (envy_bound t s hI (fun j' => if j' = j then U.a i j else ∅) (U.a i j)
      ?_ ?_ ?_) (hXij.trans (L.1 i))
    · intro j'; split_ifs with e
      · rw [e]; exact a_sub i j
      · exact Finset.empty_subset _
    · intro j'; split_ifs
      · exact le_refl _
      · exact Finset.empty_subset _
    · intro j'
      by_cases e1 : j' = j
      · rw [if_pos e1, e1]; exact piece_le_a t s F j i j
      rw [if_neg e1, piece_rr t s F hi' hj' hij e1, if_neg]
      rintro ⟨e2, e3, e4⟩
      exact hc ⟨fun e => e3 (e ▸ F.kid e2), e4⟩

theorem dump_efx (hI : I.Cancelable) (hE : E7Hyp U X t s) :
    IsCompleteEFX I.v (dump I.graph U.a U.b X (Resents U X) t s) := by
  have F := hE.facts
  have DS := dumpStructure t s F
  have L := lemma_5_4 I hI U X _ ∅ hE.props DS
  refine ⟨DS.1, DS.2.1, fun i j hij => ?_⟩
  by_cases hj : IsResented U X j
  · exact L.2.1 j hj i hij
  have hle : I.v i (dump I.graph U.a U.b X (Resents U X) t s j) ≤
      I.v i (dump I.graph U.a U.b X (Resents U X) t s i) := by
    by_cases hi : IsResented U X i
    · by_cases hjt : j = t
      · have := L.2.2.1 t i (F.kid hi)
        rw [hjt]; unfold Envies at this; exact le_of_not_gt this
      by_cases hjs : j = s
      · rw [hjs]; exact noEnvy_hs hI hE hi
      · exact noEnvy_hj hI hE hi hj hjt hjs
    · exact noEnvy_nn hI hE hi hj hij
  rintro ⟨g, -, hlt⟩
  exact absurd hlt (not_lt.2 ((I.mono i _ _ (Finset.erase_subset g _)).trans hle))

end E

end EFXMultigraph.ED


set_option autoImplicit false

open Classical

namespace EFXMultigraph.ED

open EFXMultigraph

section Prog

variable {n m : ℕ}

/-- The queries `v_k(X_k)` and `v_k(a_{k,i})` for all agents. -/
def L1 (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) : List (Fin n × Finset (Fin m)) :=
  (List.finRange n).map (fun k => (k, X k)) ++
    (List.finRange n).flatMap (fun k => (List.finRange n).map (fun i => (k, a k i)))

/-- The resent relation read off the answers. -/
def resW (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) (w : Fin n → Finset (Fin m) → ℝ)
    (k i : Fin n) : Prop :=
  k ≠ i ∧ w k (X k) < w k (a k i)

/-- The algorithm of Lemma E.7 for given `t, s`: one round of value queries, then the dumping
phase. -/
noncomputable def prog (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m))
    (X : Alloc n m) (t s : Fin n) : OracleProg n m (Alloc n m) :=
  OracleProg.bind (OracleProg.ask (L1 a X)) (fun w1 =>
    OracleProg.ret (dump Γ a b X (resW a X w1) t s))

lemma L1_length (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) :
    (L1 a X).length = n + n * n := by
  simp [L1, List.length_flatMap, List.sum_replicate]

variable {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m)

lemma resW_eq : resW U.a X (OracleProg.restrictTo (L1 U.a X) I.v) = Resents U X := by
  funext k i
  have h1 : OracleProg.restrictTo (L1 U.a X) I.v k (X k) = I.v k (X k) :=
    OracleProg.restrictTo_of_mem (by simp [L1])
  have h2 : OracleProg.restrictTo (L1 U.a X) I.v k (U.a k i) = I.v k (U.a k i) :=
    OracleProg.restrictTo_of_mem (by simp [L1])
  unfold resW Resents
  rw [h1, h2]

lemma prog_eval (t s : Fin n) : (prog I.graph U.a U.b X t s).eval I.v =
    dump I.graph U.a U.b X (Resents U X) t s := by
  simp only [prog, OracleProg.eval_bind, OracleProg.eval_ask, OracleProg.eval_ret]
  rw [resW_eq]

lemma prog_queries (t s : Fin n) : (prog I.graph U.a U.b X t s).queries I.v = n + n * n := by
  simp only [prog, OracleProg.queries_bind, OracleProg.queries_ask, OracleProg.queries_ret,
    OracleProg.eval_ask, L1_length]
  ring

end Prog

theorem main :
    PolyTimeEFXFrom fun n m I U X =>
      IsHeightOne U X ∧ ∃ t s : Fin n, (∃ x, Resents U X t x) ∧ (∀ x y, Resents U X x y → x = t) ∧
        ¬ IsResented U X s ∧ s ≠ t ∧
        (∀ h, IsResented U X h →
          I.v h (U.b h t ∪ Aset U X h) < I.v h (X h) ∧
            I.v h (U.a h s ∪ (Aset U X h \ I.graph.Eij h s)) < I.v h (X h)) ∧
        I.v s (U.a s t ∪ Dset U X s) ≤ I.v s (X s) ∧
        (∀ i, ¬ IsResented U X i → i ≠ s → i ≠ t →
          Holds I.graph X i t (U.a i t) ∨ Holds I.graph X i s (U.a i s)) := by
  have h4 : PolyTimeEFXFrom4 (fun n m I U X t s _ _ => E7Hyp U X t s) := by
    refine ⟨fun n m Γ a b X t s _ _ => prog Γ a b X t s, Polynomial.X + Polynomial.X ^ 2,
      fun n m I U X t s _ _ hI hE => ⟨?_, ?_⟩⟩
    · rw [prog_eval]; exact dump_efx hI hE
    · rw [prog_queries]
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_pow]
      have h1 : n ≤ n + m := Nat.le_add_right n m
      have h2 : n * n ≤ (n + m) ^ 2 := by rw [sq]; exact Nat.mul_le_mul h1 h1
      omega
  refine (PolyTimeEFXFrom4.exists h4).mono ?_
  rintro n m I U X - ⟨hh, t, s, -, htr, hs, hst, h1, h2, h3⟩
  exact ⟨t, s, t, t, hh, htr, hs, hst, fun h hh => ⟨(h1 h hh).1.le, (h1 h hh).2.le⟩, h2, h3⟩

end EFXMultigraph.ED


set_option autoImplicit false

open Classical

namespace EFXMultigraph.ED

open EFXMultigraph

variable {n m : ℕ}

section G

lemma Eij_sub_E' (Γ : Multigraph n m) (i j : Fin n) : Γ.Eij i j ⊆ Γ.E j := by
  rw [Eij_comm]; exact Eij_sub_E Γ j i

lemma mem_Eij_E {Γ : Multigraph n m} {i j y : Fin n} {g : Fin m} (h1 : g ∈ Γ.Eij i j)
    (h2 : g ∈ Γ.E y) : y = i ∨ y = j := by
  rw [mem_Eij] at h1; rw [mem_E, h1] at h2; exact Sym2.mem_iff.1 h2

lemma Eij_E_disj {Γ : Multigraph n m} {i k l : Fin n} (hk : i ≠ k) (hl : i ≠ l) :
    Disjoint (Γ.Eij k l) (Γ.E i) := by
  rw [Finset.disjoint_left]; intro g h1 h2
  rcases mem_Eij_E h1 h2 with h | h
  · exact hk h
  · exact hl h

/-- Two blocks `E_{h,u}` and `E_{x,y}` are disjoint unless `{h,u} = {x,y}`. -/
lemma Eij_disj' {Γ : Multigraph n m} {h u x y : Fin n} (hne : ¬ (h = x ∧ u = y) ∧ ¬ (h = y ∧ u = x)) :
    Disjoint (Γ.Eij h u) (Γ.Eij x y) := by
  apply Eij_disj
  intro e
  rcases Sym2.eq_iff.1 e with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact hne.1 ⟨e1, e2⟩
  · exact hne.2 ⟨e1, e2⟩

lemma inter_eq_empty_of_sub {Γ : Multigraph n m} {B : Finset (Fin m)} {h u x y : Fin n}
    (hB : B ⊆ Γ.Eij x y) (hne : ¬ (h = x ∧ u = y) ∧ ¬ (h = y ∧ u = x)) :
    B ∩ Γ.Eij h u = ∅ := by
  rw [← Finset.disjoint_iff_inter_eq_empty]
  exact ((Eij_disj' hne).mono_right hB).symm

lemma inter_eq_self_of_sub {Γ : Multigraph n m} {B : Finset (Fin m)} {x y : Fin n}
    (hB : B ⊆ Γ.Eij x y) : B ∩ Γ.Eij x y = B := Finset.inter_eq_left.2 hB

lemma inter_eq_self_of_sub' {Γ : Multigraph n m} {B : Finset (Fin m)} {x y : Fin n}
    (hB : B ⊆ Γ.Eij x y) : B ∩ Γ.Eij y x = B := by
  rw [Eij_comm]; exact Finset.inter_eq_left.2 hB

lemma biUnion_inter_Eij {Γ : Multigraph n m} (W : Finset (Fin n)) (h : Fin n)
    (f : Fin n → Finset (Fin m)) (hf : ∀ w, f w ⊆ Γ.Eij h w) (u : Fin n) :
    W.biUnion f ∩ Γ.Eij h u = if u ∈ W then f u else ∅ := by
  ext g
  simp only [Finset.mem_inter, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨w, hw, hg⟩, hE⟩
    have e1 := (mem_Eij Γ).1 (hf w hg)
    have e2 := (mem_Eij Γ).1 hE
    rw [e1] at e2
    by_cases hwu : w = u
    · subst hwu; rw [if_pos hw]; exact hg
    · exact absurd (Sym2.congr_right.1 e2) hwu
  · intro hg
    split_ifs at hg with hu
    · exact ⟨⟨u, hu, hg⟩, hf u hg⟩
    · simp at hg

end G

section T

variable {I : MultigraphInstance n m} (U : UnitBundles I)

lemma b_self (i : Fin n) : U.b i i = ∅ := by
  have := b_sub (U := U) i i; rw [Eij_self] at this; exact Finset.subset_empty.1 this

lemma exists_isChoose (X : Alloc n m) (i : Fin n) : ∃ B, IsChoose U X i B := by
  by_cases h : ∃ B', FreeCandidate U X i B'
  · let S : Finset (Finset (Fin m)) :=
      ((Finset.univ.filter (· ≠ i)).image (fun j => U.a i j) ∪
        (Finset.univ.filter (· ≠ i)).image (fun j => U.b j i)).filter
        (fun B => Disjoint B (allocated X))
    have hmem : ∀ B, B ∈ S ↔ FreeCandidate U X i B := by
      intro B
      simp only [S, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and, FreeCandidate]
      constructor
      · rintro ⟨⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩, hd⟩
        · exact ⟨⟨j, hj, Or.inl rfl⟩, hd⟩
        · exact ⟨⟨j, hj, Or.inr rfl⟩, hd⟩
      · rintro ⟨⟨j, hj, rfl | rfl⟩, hd⟩
        · exact ⟨Or.inl ⟨j, hj, rfl⟩, hd⟩
        · exact ⟨Or.inr ⟨j, hj, rfl⟩, hd⟩
    obtain ⟨B', hB'⟩ := h
    obtain ⟨B, hBS, hmax⟩ := S.exists_max_image (I.v i) ⟨B', (hmem B').2 hB'⟩
    exact ⟨B, fun _ => ⟨(hmem B).1 hBS, fun C hC => hmax C ((hmem C).2 hC)⟩,
      fun hn => absurd ⟨B', hB'⟩ hn⟩
  · exact ⟨∅, fun h' => absurd h' h, fun _ => rfl⟩

lemma choose_ge {X : Alloc n m} {i : Fin n} {B C : Finset (Fin m)} (hB : IsChoose U X i B)
    (hC : FreeCandidate U X i C) : I.v i C ≤ I.v i B :=
  (hB.1 ⟨C, hC⟩).2 C hC

/-- The four shapes of a unit bundle seen from agent `x`. -/
lemma unit_cases {C : Finset (Fin m)} (hC : U.IsUnit C) (x : Fin n) :
    Disjoint C (I.graph.E x) ∨
      ∃ k, k ≠ x ∧ (C = U.a x k ∨ C = U.b x k ∨ C = U.a k x ∨ C = U.b k x) := by
  obtain ⟨i, j, hij, hC⟩ := hC
  by_cases hx : x = i
  · subst hx; right; exact ⟨j, hij.symm, by rcases hC with h | h <;> simp [h]⟩
  by_cases hy : x = j
  · subst hy; right; exact ⟨i, hij, by rcases hC with h | h <;> simp [h]⟩
  left
  rcases hC with h | h <;> rw [h]
  · exact Finset.disjoint_of_subset_left (a_sub i j) (Eij_E_disj hx hy)
  · exact Finset.disjoint_of_subset_left (b_sub i j) (Eij_E_disj hx hy)

lemma unit_le_a {x k : Fin n} {C : Finset (Fin m)}
    (h : C = U.a x k ∨ C = U.b x k ∨ C = U.a k x ∨ C = U.b k x) :
    I.v x C ≤ I.v x (U.a x k) := vle_a x k C (by rcases h with h | h | h | h <;> simp [h])

lemma v_of_disj {x : Fin n} {C : Finset (Fin m)} (h : Disjoint C (I.graph.E x)) :
    I.v x C = I.v x ∅ := by
  rw [I.supported x C, Finset.disjoint_iff_inter_eq_empty.1 h]

/-- An agent who resents nobody values every unit bundle at most as her own bundle. -/
lemma unit_le_of_noResent {Y : Alloc n m} {x : Fin n} (hx : ∀ y, ¬ Resents U Y x y)
    {C : Finset (Fin m)} (hC : U.IsUnit C) : I.v x C ≤ I.v x (Y x) := by
  rcases unit_cases U hC x with h | ⟨k, hk, h⟩
  · rw [v_of_disj h]; exact vmono_empty x _
  · exact (unit_le_a U h).trans (le_of_not_gt fun hlt => hx k ⟨hk.symm, hlt⟩)

lemma acyc_of_rank {R : Fin n → Fin n → Prop} (f : Fin n → ℕ) (hf : ∀ u w, R u w → f w < f u)
    (hin : ∀ w u u', R u w → R u' w → u = u') : (SimpleGraph.fromRel R).IsAcyclic := by
  intro v c hc
  obtain ⟨x, hx, hmin⟩ := c.support.toFinset.exists_min_image f ⟨v, by simp⟩
  rw [List.mem_toFinset] at hx
  have hc' : (c.rotate x hx).IsCycle := hc.rotate hx
  set d := c.rotate x hx
  have hmin' : ∀ y ∈ d.support, f x ≤ f y := by
    intro y hy
    exact hmin y (List.mem_toFinset.2 ((c.mem_support_rotate_iff x hx).1 hy))
  have hnn := hc'.not_nil
  have hy := SimpleGraph.Walk.adj_snd hnn
  have hz := SimpleGraph.Walk.adj_penultimate hnn
  have hne := hc'.snd_ne_penultimate
  have hfy := hmin' _ (d.getVert_mem_support 1)
  have hfz := hmin' _ (d.getVert_mem_support (d.length - 1))
  rw [SimpleGraph.fromRel_adj] at hy hz
  have ry : R d.snd x := by
    rcases hy.2 with h | h
    · exact absurd (hf _ _ h) (not_lt.2 hfy)
    · exact h
  have rz : R d.penultimate x := by
    rcases hz.2 with h | h
    · exact h
    · exact absurd (hf _ _ h) (not_lt.2 hfz)
  exact hne (hin x _ _ ry rz)

/-- A basic-type allocation in which only `c` resents anybody is height-one. -/
lemma heightOne_of_star {Y : Alloc n m} (c : Fin n) (hO : IsOrientation I.graph Y)
    (hU : IsUnitary U Y) (hc : ∀ x y, Resents U Y x y → x = c)
    (hfix : ∀ y, Resents U Y c y → Y y = U.a y c) : IsHeightOne U Y := by
  have hF : ResentForest U Y := by
    refine ⟨acyc_of_rank (fun u => if u = c then 1 else 0) ?_ ?_, ?_⟩
    · intro u w h
      have hu := hc u w h
      have hw : w ≠ c := fun e => h.1 (hu.trans e.symm)
      simp [hu, hw]
    · intro w u u' h h'; rw [hc u w h, hc u' w h']
    · intro u w h h'; exact h.1 ((hc u w h).trans (hc w u h').symm)
  refine ⟨⟨hO, hU, hF, fun i j h => ?_⟩, fun u w z h h' => ?_⟩
  · have e := hc i j h; subst e; exact hfix j h
  · exact h.1 ((hc u w h).trans (hc w z h').symm)

/-- The `E_{h,u}`-block of `A_h(Y)`. -/
lemma aset_block (Y : Alloc n m) (h u : Fin n) :
    Aset U Y h ∩ I.graph.Eij h u ⊆
      if u ≠ h ∧ Y h ∩ I.graph.Eij h u = ∅ then Acomp U Y h u else ∅ := by
  intro g hg
  rw [Finset.mem_inter] at hg
  obtain ⟨hA, hE⟩ := hg
  unfold Aset at hA
  rw [Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion] at hA
  rcases hA with ⟨w, hw, hg⟩ | ⟨w, hw, hg⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    have hwu : w = u := by
      have e1 := (mem_Eij I.graph).1 (a_sub h w hg)
      have e2 := (mem_Eij I.graph).1 hE
      rw [e1] at e2; exact Sym2.congr_right.1 e2
    subst hwu
    rw [if_pos ⟨hw.1, hw.2.1⟩]
    unfold Acomp; rw [if_neg (by rw [hw.2.2]; simp)]; exact hg
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    have hwu : w = u := by
      have e1 := (mem_Eij I.graph).1 (Finset.sdiff_subset hg)
      have e2 := (mem_Eij I.graph).1 hE
      rw [e1] at e2; exact Sym2.congr_right.1 e2
    subst hwu
    rw [if_pos ⟨hw.1, hw.2.1⟩]
    unfold Acomp; rw [if_pos hw.2.2]; exact hg

lemma acomp_of_empty {Y : Alloc n m} {h u : Fin n} (hY : Y u ∩ I.graph.Eij h u = ∅) :
    Acomp U Y h u = U.a h u := by
  unfold Acomp; rw [if_neg (by rw [hY]; simp)]

lemma acomp_of_holds {Y : Alloc n m} {h u : Fin n} (hY : Y u ∩ I.graph.Eij u h = U.a u h) :
    Acomp U Y h u ⊆ U.b u h := by
  unfold Acomp
  split_ifs with hn
  · intro g hg
    rw [Finset.mem_sdiff] at hg
    have hgE : g ∈ U.a u h ∪ U.b u h := by rw [U.cover, Eij_comm]; exact hg.1
    rcases Finset.mem_union.1 hgE with h1 | h1
    · rw [← hY] at h1; exact absurd (Finset.mem_inter.1 h1).1 hg.2
    · exact h1
  · have hae : U.a u h = ∅ := by
      rw [← hY, Eij_comm]; exact Finset.not_nonempty_iff_eq_empty.1 hn
    intro g hg
    have hgE : g ∈ U.a u h ∪ U.b u h := by rw [U.cover, Eij_comm]; exact a_sub h u hg
    rw [hae, Finset.empty_union] at hgE; exact hgE

/-- Blockwise comparison. -/
lemma bound_blocks (hI : I.Cancelable) (h : Fin n) (S Z : Finset (Fin m)) (T : Fin n → Finset (Fin m))
    (hT : ∀ u, T u ⊆ I.graph.Eij h u) (hle : ∀ u, I.v h (S ∩ I.graph.Eij h u) ≤ I.v h (T u))
    (hTZ : ∀ u, T u ⊆ Z) : I.v h S ≤ I.v h Z := by
  rw [I.supported h S, E_eq_biUnion, Finset.inter_biUnion]
  refine le_trans (block hI h Finset.univ (fun u => I.graph.Eij h u) _ T
    (fun u _ => Finset.inter_subset_right) (fun u _ => hT u) ?_ (fun u _ => hle u)) ?_
  · intro j _ j' _ hne; apply Eij_disj; intro e; exact hne (Sym2.congr_right.1 e)
  · apply I.mono; intro g hg; rw [Finset.mem_biUnion] at hg
    obtain ⟨u, -, hu⟩ := hg; exact hTZ u hu

end T

end EFXMultigraph.ED


set_option autoImplicit false

open Classical

namespace EFXMultigraph.ED

open EFXMultigraph

variable {n m : ℕ}

section Blk

variable (a b : Fin n → Fin n → Finset (Fin m)) (res : Fin n → Fin n → Prop) (p Q R1 : Fin n)

/-- The new bundles of Lemma E.8, block by block: `blk8 u w = X'_u ∩ E_{u,w}`. -/
noncomputable def blk8 (u w : Fin n) : Finset (Fin m) :=
  if u = R1 then (if w = Q then b Q R1 else a R1 w)
  else if u = Q then (if w = R1 then a Q R1 else ∅)
  else if u = p then (if w = Q then a p Q else ∅)
  else if res p u then (if w = p then a u p else if w = Q then a u Q else ∅)
  else (if w = Q then a u Q else ∅)

/-- The allocation `X'` of Lemma E.8. -/
noncomputable def Y8 : Alloc n m := fun u => (Finset.univ : Finset (Fin n)).biUnion (blk8 a b res p Q R1 u)

lemma blk8_cases (u w : Fin n) :
    blk8 a b res p Q R1 u w = a u w ∨ blk8 a b res p Q R1 u w = b w u ∨
      blk8 a b res p Q R1 u w = ∅ := by
  unfold blk8
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 <;> subst_vars <;> simp

end Blk

section B8

variable {I : MultigraphInstance n m} (U : UnitBundles I) (res : Fin n → Fin n → Prop) (p Q R1 : Fin n)

lemma blk8_sub (u w : Fin n) : blk8 U.a U.b res p Q R1 u w ⊆ I.graph.Eij u w := by
  rcases blk8_cases U.a U.b res p Q R1 u w with h | h | h <;> rw [h]
  · exact a_sub u w
  · rw [Eij_comm]; exact b_sub w u
  · exact Finset.empty_subset _

lemma Y8_inter (u w : Fin n) :
    Y8 U.a U.b res p Q R1 u ∩ I.graph.Eij u w = blk8 U.a U.b res p Q R1 u w := by
  unfold Y8
  rw [biUnion_inter_Eij _ u _ (blk8_sub U res p Q R1 u), if_pos (Finset.mem_univ _)]

lemma blk8_sub_Y8 (u w : Fin n) : blk8 U.a U.b res p Q R1 u w ⊆ Y8 U.a U.b res p Q R1 u := by
  intro g hg; unfold Y8; rw [Finset.mem_biUnion]; exact ⟨w, Finset.mem_univ _, hg⟩

lemma Y8_sub_E (u : Fin n) : Y8 U.a U.b res p Q R1 u ⊆ I.graph.E u := by
  intro g hg; unfold Y8 at hg; rw [Finset.mem_biUnion] at hg
  obtain ⟨w, -, hw⟩ := hg; exact Eij_sub_E _ u w (blk8_sub U res p Q R1 u w hw)

lemma Y8_single {u w0 : Fin n} {B : Finset (Fin m)}
    (h : ∀ w, blk8 U.a U.b res p Q R1 u w = if w = w0 then B else ∅) :
    Y8 U.a U.b res p Q R1 u = B := by
  ext g; unfold Y8; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, h]
  constructor
  · rintro ⟨w, hw⟩; split_ifs at hw
    · exact hw
    · simp at hw
  · intro hg; exact ⟨w0, by simp [hg]⟩

variable {p Q R1}

lemma blk8_disj (hpQ : p ≠ Q) (hpR : p ≠ R1) (hQR : Q ≠ R1) (hpp : ¬ res p p)
    (hQ : res p Q) (hR : ¬ res p R1) {u w : Fin n} (huw : u ≠ w) :
    Disjoint (blk8 U.a U.b res p Q R1 u w) (blk8 U.a U.b res p Q R1 w u) := by
  unfold blk8
  split_ifs <;> subst_vars <;> first
    | exact Finset.disjoint_empty_left _
    | exact Finset.disjoint_empty_right _
    | exact (U.disjoint _ _)
    | exact (U.disjoint _ _).symm
    | (exfalso; tauto)
    | skip

end B8

end EFXMultigraph.ED


set_option autoImplicit false

open Classical

namespace EFXMultigraph.ED

open EFXMultigraph

variable {n m : ℕ}

section F8

variable {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m) (p Q R1 : Fin n)

/-- The facts about the allocation of Lemma E.8 used in its proof (with `Q = q_k`, `R1 = r_1`):
agents resented by `p` are the `q_i`, the other non-resented agents the `r_j`. -/
structure F8 : Prop where
  hob : IsHeightOne U X
  resp : ∀ x y, Resents U X x y → x = p
  pQ : Resents U X p Q
  R1nr : ¬ IsResented U X R1
  hpR : p ≠ R1
  maxQ : ∀ y, Resents U X p y → I.v p (U.a p y) ≤ I.v p (U.a p Q)
  hold : ∀ x, ¬ IsResented U X x → x ≠ p → X x = U.a x Q
  chooseB : ∃ B, IsChoose U (updateDAssign U X p Q) Q B ∧ I.v Q B < I.v Q (U.a Q R1)
  dual1 : ∀ x, ¬ IsResented U X x → x ≠ p → x ≠ R1 →
    I.v x (U.b Q x ∪ (Finset.univ.filter fun u => u ≠ x ∧ u ≠ Q).biUnion (U.a x)) ≤ I.v x (U.a x Q)
  dual2 : I.v p (U.b Q p ∪ (Finset.univ.filter fun x => ¬ IsResented U X x ∧ x ≠ p).biUnion (U.a p) ∪
      (Finset.univ.filter fun y => Resents U X p y ∧ y ≠ Q).biUnion (fun y => U.b y p)) ≤
    I.v p (U.a p Q)
  e8 : I.v R1 (U.a R1 Q ∪ U.b p R1 ∪
      (Finset.univ.filter fun y => Resents U X p y ∧ y ≠ Q).biUnion (fun y => U.b y R1)) ≤
    I.v R1 (U.b Q R1 ∪ U.a R1 p ∪ (Finset.univ.filter fun y => Resents U X p y ∧ y ≠ Q).biUnion (U.a R1))

variable {U X p Q R1}

section Basic

variable (F : F8 U X p Q R1)
include F

lemma F8.hpQ : p ≠ Q := F.pQ.1
lemma F8.hQR : Q ≠ R1 := fun e => F.R1nr ⟨p, e ▸ F.pQ⟩
lemma F8.hpp : ¬ Resents U X p p := fun h => h.1 rfl
lemma F8.pnr : ¬ IsResented U X p := by
  rintro ⟨k, hk⟩; exact F.hob.2 k p Q hk F.pQ
lemma F8.hR : ¬ Resents U X p R1 := fun h => F.R1nr ⟨p, h⟩
lemma F8.qnotR {u : Fin n} (h : Resents U X p u) : u ≠ R1 := fun e => F.hR (e ▸ h)
lemma F8.qnotp {u : Fin n} (h : Resents U X p u) : u ≠ p := fun e => h.1 e.symm
lemma F8.rnotq {u : Fin n} (h : ¬ IsResented U X u) : ¬ Resents U X p u := fun h' => h ⟨p, h'⟩
lemma F8.rnotQ {u : Fin n} (h : ¬ IsResented U X u) : u ≠ Q := fun e => h ⟨p, e ▸ F.pQ⟩
lemma F8.cases (u : Fin n) : u = p ∨ Resents U X p u ∨ (¬ IsResented U X u ∧ u ≠ p) := by
  by_cases hu : u = p
  · exact Or.inl hu
  by_cases hr : IsResented U X u
  · obtain ⟨k, hk⟩ := hr; right; left; rw [← F.resp k u hk]; exact hk
  · exact Or.inr (Or.inr ⟨hr, hu⟩)


lemma F8.blk_R1 (w : Fin n) : (blk8 U.a U.b (Resents U X) p Q R1) R1 w = if w = Q then U.b Q R1 else U.a R1 w := by
  unfold blk8; rw [if_pos rfl]

lemma F8.blk_Q (w : Fin n) : (blk8 U.a U.b (Resents U X) p Q R1) Q w = if w = R1 then U.a Q R1 else ∅ := by
  unfold blk8; rw [if_neg F.hQR, if_pos rfl]

lemma F8.blk_p (w : Fin n) : (blk8 U.a U.b (Resents U X) p Q R1) p w = if w = Q then U.a p Q else ∅ := by
  unfold blk8; rw [if_neg F.hpR, if_neg F.hpQ, if_pos rfl]

lemma F8.blk_q {u : Fin n} (hu : Resents U X p u) (huQ : u ≠ Q) (w : Fin n) :
    (blk8 U.a U.b (Resents U X) p Q R1) u w = if w = p then U.a u p else if w = Q then U.a u Q else ∅ := by
  unfold blk8; rw [if_neg (F.qnotR hu), if_neg huQ, if_neg (F.qnotp hu), if_pos hu]

lemma F8.blk_r {u : Fin n} (hu : ¬ IsResented U X u) (hup : u ≠ p) (huR : u ≠ R1) (w : Fin n) :
    (blk8 U.a U.b (Resents U X) p Q R1) u w = if w = Q then U.a u Q else ∅ := by
  unfold blk8; rw [if_neg huR, if_neg (F.rnotQ hu), if_neg hup, if_neg (F.rnotq hu)]

lemma F8.blk_xQ {x : Fin n} (hxR : x ≠ R1) (hxQ : x ≠ Q) : (blk8 U.a U.b (Resents U X) p Q R1) x Q = U.a x Q := by
  rcases F.cases x with h | h | ⟨h1, h2⟩
  · subst h; rw [F.blk_p, if_pos rfl]
  · rw [F.blk_q h hxQ, if_neg F.hpQ.symm, if_pos rfl]
  · rw [F.blk_r h1 h2 hxR, if_pos rfl]

lemma F8.blk_R1Q : (blk8 U.a U.b (Resents U X) p Q R1) R1 Q = U.b Q R1 := by rw [F.blk_R1, if_pos rfl]
lemma F8.blk_R1w {w : Fin n} (hw : w ≠ Q) : (blk8 U.a U.b (Resents U X) p Q R1) R1 w = U.a R1 w := by rw [F.blk_R1, if_neg hw]
lemma F8.blk_QR1 : (blk8 U.a U.b (Resents U X) p Q R1) Q R1 = U.a Q R1 := by rw [F.blk_Q, if_pos rfl]
lemma F8.blk_qp {u : Fin n} (hu : Resents U X p u) (huQ : u ≠ Q) : (blk8 U.a U.b (Resents U X) p Q R1) u p = U.a u p := by
  rw [F.blk_q hu huQ, if_pos rfl]

omit F in
lemma sub_Y {u w : Fin n} {B : Finset (Fin m)} (h : (blk8 U.a U.b (Resents U X) p Q R1) u w = B) : B ⊆ (Y8 U.a U.b (Resents U X) p Q R1) u := by
  rw [← h]; exact blk8_sub_Y8 U _ p Q R1 _ _

lemma F8.Yp : (Y8 U.a U.b (Resents U X) p Q R1) p = U.a p Q := Y8_single U _ p Q R1 (F.blk_p)

lemma F8.Yr {u : Fin n} (hu : ¬ IsResented U X u) (hup : u ≠ p) (huR : u ≠ R1) :
    (Y8 U.a U.b (Resents U X) p Q R1) u = U.a u Q := Y8_single U _ p Q R1 (F.blk_r hu hup huR)

lemma F8.Y_orient : IsOrientation I.graph (Y8 U.a U.b (Resents U X) p Q R1) := by
  refine ⟨fun u w huw => ?_, fun u => Y8_sub_E U _ p Q R1 u⟩
  show Disjoint ((Y8 U.a U.b (Resents U X) p Q R1) u) ((Y8 U.a U.b (Resents U X) p Q R1) w)
  rw [Finset.disjoint_left]
  intro g h1 h2
  unfold Y8 at h1 h2
  rw [Finset.mem_biUnion] at h1 h2
  obtain ⟨x, -, hx⟩ := h1
  obtain ⟨y, -, hy⟩ := h2
  have e1 := (mem_Eij I.graph).1 (blk8_sub U _ p Q R1 u x hx)
  have e2 := (mem_Eij I.graph).1 (blk8_sub U _ p Q R1 w y hy)
  rw [e1] at e2
  rcases Sym2.eq_iff.1 e2 with ⟨e3, -⟩ | ⟨e3, e4⟩
  · exact huw e3
  · subst e3; subst e4
    exact Finset.disjoint_left.1 (blk8_disj U (Resents U X) F.hpQ F.hpR F.hQR F.hpp F.pQ F.hR huw)
      hx hy

omit F in
lemma F8.Y_holds (u w : Fin n) : Holds I.graph (Y8 U.a U.b (Resents U X) p Q R1) u w ((blk8 U.a U.b (Resents U X) p Q R1) u w) := Y8_inter U _ p Q R1 u w

/-- Nobody but `Q` resents anybody in `X'`. -/
lemma F8.noRes {x : Fin n} (hxQ : x ≠ Q) (y : Fin n) : ¬ Resents U (Y8 U.a U.b (Resents U X) p Q R1) x y := by
  rintro ⟨hxy, hlt⟩
  apply absurd hlt; apply not_lt.2
  by_cases hxR : x = R1
  · rw [hxR] at hxy ⊢
    by_cases hyQ : y = Q
    · rw [hyQ]
      refine le_trans (I.mono _ _ _ (Finset.subset_union_left.trans Finset.subset_union_left))
        (F.e8.trans (I.mono _ _ _ ?_))
      apply Finset.union_subset (Finset.union_subset (sub_Y F.blk_R1Q) (sub_Y (F.blk_R1w F.hpQ)))
      intro g hg
      rw [Finset.mem_biUnion] at hg
      obtain ⟨z, hz, hgz⟩ := hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      exact sub_Y (F.blk_R1w hz.2) hgz
    · exact I.mono _ _ _ (sub_Y (F.blk_R1w hyQ))
  rcases F.cases x with hxp | hq | ⟨hr, hxp⟩
  · rw [hxp] at hxy ⊢
    rw [F.Yp]
    rcases F.cases y with hyp | hq | ⟨hr, hyp⟩
    · exact absurd hyp.symm hxy
    · exact F.maxQ y hq
    · have h1 : I.v p (U.a p y) ≤ I.v p (X p) := le_of_not_gt fun h => hr ⟨p, hxy, h⟩
      exact h1.trans F.pQ.2.le
  · have hXx : X x = U.a x p := F.hob.1.2.2.2 p x hq
    have h1 : I.v x (U.a x y) ≤ I.v x (X x) := le_of_not_gt fun h => F.hob.2 p x y hq ⟨hxy, h⟩
    refine h1.trans (I.mono _ _ _ ?_)
    rw [hXx]; exact sub_Y (F.blk_qp hq hxQ)
  · have hXx : X x = U.a x Q := F.hold x hr hxp
    have h1 : I.v x (U.a x y) ≤ I.v x (X x) := le_of_not_gt fun h =>
      hxp (F.resp x y ⟨hxy, h⟩)
    refine h1.trans (I.mono _ _ _ ?_)
    rw [hXx]; exact sub_Y (F.blk_xQ hxR hxQ)

lemma F8.tres (x y : Fin n) (h : Resents U (Y8 U.a U.b (Resents U X) p Q R1) x y) : x = Q := by
  by_contra hx; exact F.noRes hx y h



lemma F8.upd_Q : (updateDAssign U X p Q) Q = ∅ := by simp [updateDAssign]
lemma F8.upd_p : (updateDAssign U X p Q) p = U.a p Q := by
  simp [updateDAssign, Function.update_of_ne F.hpQ]
lemma F8.upd_o {w : Fin n} (hwp : w ≠ p) (hwQ : w ≠ Q) : (updateDAssign U X p Q) w = X w := by
  simp [updateDAssign, Function.update_of_ne hwp, Function.update_of_ne hwQ]

lemma F8.upd_sub_E (w : Fin n) : (updateDAssign U X p Q) w ⊆ I.graph.E w := by
  by_cases hwQ : w = Q
  · rw [hwQ, F.upd_Q]; exact Finset.empty_subset _
  by_cases hwp : w = p
  · rw [hwp, F.upd_p]; exact (a_sub p Q).trans (Eij_sub_E _ p Q)
  · rw [F.upd_o hwp hwQ]; exact F.hob.1.1.2 w

lemma F8.upd_blk {k : Fin n} (hkQ : k ≠ Q) : (updateDAssign U X p Q) k ∩ I.graph.Eij Q k ⊆ U.a k Q := by
  rcases F.cases k with hk | hk | ⟨hr, hkp⟩
  · rw [hk, F.upd_p]; exact Finset.inter_subset_left
  · rw [F.upd_o (F.qnotp hk) hkQ, F.hob.1.2.2.2 p k hk]
    rw [inter_eq_empty_of_sub (a_sub k p)]
    · exact Finset.empty_subset _
    · constructor
      · rintro ⟨e1, -⟩; exact hkQ e1.symm
      · rintro ⟨e1, -⟩; exact F.hpQ e1.symm
  · rw [F.upd_o hkp hkQ, F.hold k hr hkp]; exact Finset.inter_subset_left

lemma F8.upd_blk_q {k : Fin n} (hk : Resents U X p k) (hkQ : k ≠ Q) :
    (updateDAssign U X p Q) k ∩ I.graph.Eij Q k = ∅ := by
  rw [F.upd_o (F.qnotp hk) hkQ, F.hob.1.2.2.2 p k hk]
  apply inter_eq_empty_of_sub (a_sub k p)
  constructor
  · rintro ⟨e1, -⟩; exact hkQ e1.symm
  · rintro ⟨e1, -⟩; exact F.hpQ e1.symm

lemma F8.free_of {k : Fin n} (hkQ : k ≠ Q) {C : Finset (Fin m)} (hC : C ⊆ I.graph.Eij Q k)
    (hd : ∀ g ∈ C, g ∈ (updateDAssign U X p Q) k ∩ I.graph.Eij Q k → False) : Disjoint C (allocated (updateDAssign U X p Q)) := by
  rw [Finset.disjoint_left]
  intro g hg hal
  unfold allocated at hal
  rw [Finset.mem_biUnion] at hal
  obtain ⟨w, -, hw⟩ := hal
  rcases mem_Eij_E (hC hg) (F.upd_sub_E w hw) with e | e
  · rw [e, F.upd_Q] at hw; simp at hw
  · rw [e] at hw; exact hd g hg (Finset.mem_inter.2 ⟨hw, hC hg⟩)

lemma F8.qbound {k : Fin n} (hkQ : k ≠ Q) {C : Finset (Fin m)}
    (hC : C = U.a Q k ∨ C = U.b k Q)
    (hd : ∀ g ∈ C, g ∈ (updateDAssign U X p Q) k ∩ I.graph.Eij Q k → False) : I.v Q C < I.v Q (U.a Q R1) := by
  obtain ⟨B0, hB0, hlt⟩ := F.chooseB
  have hsub : C ⊆ I.graph.Eij Q k := by
    rcases hC with h | h <;> rw [h]
    · exact a_sub Q k
    · rw [Eij_comm]; exact b_sub k Q
  exact lt_of_le_of_lt (choose_ge U hB0 ⟨⟨k, hkQ, hC⟩, F.free_of hkQ hsub hd⟩) hlt

lemma F8.bkQ_bound {k : Fin n} (hkQ : k ≠ Q) : I.v Q (U.b k Q) < I.v Q (U.a Q R1) := by
  refine F.qbound hkQ (Or.inr rfl) fun g hg h => ?_
  exact Finset.disjoint_left.1 (U.disjoint k Q) (F.upd_blk hkQ h) hg

/-- Whom `Q` may resent in `X'`. -/
lemma F8.resQ {y : Fin n} (h : Resents U (Y8 U.a U.b (Resents U X) p Q R1) Q y) :
    y = p ∨ (¬ IsResented U X y ∧ y ≠ p ∧ y ≠ R1) := by
  have hYQ : I.v Q (U.a Q R1) ≤ I.v Q ((Y8 U.a U.b (Resents U X) p Q R1) Q) := I.mono _ _ _ (sub_Y F.blk_QR1)
  rcases F.cases y with hy | hy | ⟨hr, hyp⟩
  · exact Or.inl hy
  · exfalso
    have hyQ : y ≠ Q := fun e => h.1 e.symm
    have := F.qbound hyQ (Or.inl rfl) fun g _ hg => by rw [F.upd_blk_q hy hyQ] at hg; simp at hg
    exact absurd h.2 (not_lt.2 (this.le.trans hYQ))
  · refine Or.inr ⟨hr, hyp, fun e => ?_⟩
    rw [e] at h; exact absurd h.2 (not_lt.2 hYQ)

lemma F8.hfix {y : Fin n} (h : Resents U (Y8 U.a U.b (Resents U X) p Q R1) Q y) : (Y8 U.a U.b (Resents U X) p Q R1) y = U.a y Q := by
  rcases F.resQ h with e | ⟨hr, hyp, hyR⟩
  · rw [e]; exact F.Yp
  · exact F.Yr hr hyp hyR

lemma F8.unitary : IsUnitary U (Y8 U.a U.b (Resents U X) p Q R1) := by
  intro i
  refine ⟨fun j hji => ?_, fun C hC hd => ?_⟩
  · have h := F8.Y_holds (U := U) (X := X) (p := p) (Q := Q) (R1 := R1) i j
    rcases blk8_cases U.a U.b (Resents U X) p Q R1 i j with e | e | e <;> rw [e] at h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  by_cases hiQ : i = Q
  swap
  · exact unit_le_of_noResent U (F.noRes hiQ) hC
  rw [hiQ]
  have hYQ : I.v Q (U.a Q R1) ≤ I.v Q ((Y8 U.a U.b (Resents U X) p Q R1) Q) := I.mono _ _ _ (sub_Y F.blk_QR1)
  rcases unit_cases U hC Q with h | ⟨k, hkQ, h⟩
  · rw [v_of_disj h]; exact vmono_empty Q _
  by_cases hkR : k = R1
  · rw [hkR] at h; exact (unit_le_a U h).trans hYQ
  have haY : U.a k Q ⊆ (Y8 U.a U.b (Resents U X) p Q R1) k := sub_Y (F.blk_xQ hkR hkQ)
  have hall : ∀ g ∈ C, g ∈ (Y8 U.a U.b (Resents U X) p Q R1) k → False := fun g hg hY =>
    Finset.disjoint_left.1 hd hg (by unfold allocated; exact Finset.mem_biUnion.2 ⟨k, by simp, hY⟩)
  rcases h with e | e | e | e
  · refine (F.qbound hkQ (Or.inl e) fun g hg h => ?_).le.trans hYQ
    exact hall g hg (haY (F.upd_blk hkQ h))
  · rw [e]
    exact ((U.balanced Q k).2.trans (min_le_right _ _)).trans ((F.bkQ_bound hkQ).le.trans hYQ)
  · have hCe : C = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro g hg
      exact hall g hg (haY (e ▸ hg))
    rw [hCe]; exact vmono_empty Q _
  · rw [e]; exact (F.bkQ_bound hkQ).le.trans hYQ

lemma F8.heightOne : IsHeightOne U (Y8 U.a U.b (Resents U X) p Q R1) :=
  heightOne_of_star U Q F.Y_orient F.unitary F.tres (fun y h => F.hfix h)

lemma F8.snr : ¬ IsResented U (Y8 U.a U.b (Resents U X) p Q R1) R1 := by
  rintro ⟨k, hk⟩
  have e := F.tres k R1 hk
  rw [e] at hk
  rcases F.resQ hk with h | ⟨-, -, h⟩
  · exact F.hpR h.symm
  · exact h rfl

lemma F8.H3 (i : Fin n) (hiR : i ≠ R1) (hiQ : i ≠ Q) : Holds I.graph (Y8 U.a U.b (Resents U X) p Q R1) i Q (U.a i Q) := by
  have h := F8.Y_holds (U := U) (X := X) (p := p) (Q := Q) (R1 := R1) i Q
  rwa [F.blk_xQ hiR hiQ] at h


lemma F8.apQ_ne : (U.a p Q).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]; intro e
  have := F.pQ.2; rw [e] at this
  exact absurd this (not_lt.2 (vmono_empty p _))

lemma F8.Yh (u w : Fin n) : (Y8 U.a U.b (Resents U X) p Q R1) u ∩ I.graph.Eij u w = (blk8 U.a U.b (Resents U X) p Q R1) u w :=
  F8.Y_holds (U := U) (X := X) (p := p) (Q := Q) (R1 := R1) u w

lemma F8.Yh' (u w : Fin n) : (Y8 U.a U.b (Resents U X) p Q R1) u ∩ I.graph.Eij w u = (blk8 U.a U.b (Resents U X) p Q R1) u w := by
  rw [Eij_comm]; exact F.Yh u w

/-- The blocks of `A_p(X')`. -/
lemma F8.asetP (u : Fin n) : Aset U (Y8 U.a U.b (Resents U X) p Q R1) p ∩ I.graph.Eij p u ⊆
    (if u = Q then ∅ else if Resents U X p u then U.b u p else if u = R1 then U.b R1 p
      else if u = p then ∅ else U.a p u) := by
  refine (aset_block U (Y8 U.a U.b (Resents U X) p Q R1) p u).trans ?_
  by_cases huQ : u = Q
  · rw [if_pos huQ, if_neg]; rintro ⟨-, h⟩
    rw [F.Yh, huQ, F.blk_p, if_pos rfl] at h; exact F.apQ_ne.ne_empty h
  rw [if_neg huQ]
  by_cases hup : u = p
  · rw [if_neg (fun h => h.1 hup)]; exact Finset.empty_subset _
  have hc : u ≠ p ∧ (Y8 U.a U.b (Resents U X) p Q R1) p ∩ I.graph.Eij p u = ∅ := ⟨hup, by rw [F.Yh, F.blk_p, if_neg huQ]⟩
  rw [if_pos hc]
  by_cases hq : Resents U X p u
  · rw [if_pos hq]; exact acomp_of_holds U ((F.Yh u p).trans (F.blk_qp hq huQ))
  rw [if_neg hq]
  by_cases huR : u = R1
  · rw [if_pos huR, huR]; exact acomp_of_holds U ((F.Yh R1 p).trans (F.blk_R1w F.hpQ))
  rw [if_neg huR, if_neg hup]
  have hr : ¬ IsResented U X u := by
    rcases F.cases u with h | h | ⟨h, -⟩
    · exact absurd h hup
    · exact absurd h hq
    · exact h
  rw [acomp_of_empty U ((F.Yh' u p).trans (by rw [F.blk_r hr hup huR, if_neg F.hpQ]))]

/-- The blocks of `A_h(X')` for a resented `r_j`. -/
lemma F8.asetR {h : Fin n} (hr : ¬ IsResented U X h) (hhp : h ≠ p) (hhR : h ≠ R1) (u : Fin n) :
    Aset U (Y8 U.a U.b (Resents U X) p Q R1) h ∩ I.graph.Eij h u ⊆
      (if u = Q then ∅ else if u = R1 then U.b R1 h else if u = h then ∅ else U.a h u) := by
  have hhQ : h ≠ Q := F.rnotQ hr
  refine (aset_block U (Y8 U.a U.b (Resents U X) p Q R1) h u).trans ?_
  by_cases hc : u ≠ h ∧ (Y8 U.a U.b (Resents U X) p Q R1) h ∩ I.graph.Eij h u = ∅
  swap
  · rw [if_neg hc]; exact Finset.empty_subset _
  rw [if_pos hc]
  by_cases huQ : u = Q
  · rw [if_pos huQ]
    have h1 := hc.2
    rw [F.Yh, huQ, F.blk_r hr hhp hhR, if_pos rfl] at h1
    rw [huQ, acomp_of_empty U ((F.Yh' Q h).trans (by rw [F.blk_Q, if_neg hhR])), h1]
  rw [if_neg huQ]
  by_cases huR : u = R1
  · rw [if_pos huR, huR]; exact acomp_of_holds U ((F.Yh R1 h).trans (F.blk_R1w hhQ))
  rw [if_neg huR, if_neg hc.1]
  have hb : (blk8 U.a U.b (Resents U X) p Q R1) u h = ∅ := by
    rcases F.cases u with e | e | ⟨e1, e2⟩
    · rw [e, F.blk_p, if_neg hhQ]
    · rw [F.blk_q e huQ, if_neg hhp, if_neg hhQ]
    · rw [F.blk_r e1 e2 huR, if_neg hhQ]
  rw [acomp_of_empty U ((F.Yh' u h).trans hb)]

lemma F8.H1p (hI : I.Cancelable) :
    I.v p (U.b p Q ∪ Aset U (Y8 U.a U.b (Resents U X) p Q R1) p) ≤ I.v p ((Y8 U.a U.b (Resents U X) p Q R1) p) ∧
      I.v p (U.a p R1 ∪ (Aset U (Y8 U.a U.b (Resents U X) p Q R1) p \ I.graph.Eij p R1)) ≤ I.v p ((Y8 U.a U.b (Resents U X) p Q R1) p) := by
  have hZ := F.dual2
  rw [← F.Yp] at hZ
  have hT : ∀ u, (if u = Q then U.b Q p else if Resents U X p u then U.b u p else if u = p then ∅
      else U.a p u) ⊆ I.graph.Eij p u := by
    intro u; split_ifs with h1 h2 h3
    · rw [h1, Eij_comm]; exact b_sub Q p
    · rw [Eij_comm]; exact b_sub u p
    · exact Finset.empty_subset _
    · exact a_sub p u
  have hTZ : ∀ u, (if u = Q then U.b Q p else if Resents U X p u then U.b u p else if u = p then ∅
      else U.a p u) ⊆ U.b Q p ∪ (Finset.univ.filter fun x => ¬ IsResented U X x ∧ x ≠ p).biUnion (U.a p) ∪
      (Finset.univ.filter fun y => Resents U X p y ∧ y ≠ Q).biUnion (fun y => U.b y p) := by
    intro u; split_ifs with h1 h2 h3
    · exact Finset.subset_union_left.trans Finset.subset_union_left
    · intro g hg; apply Finset.mem_union_right; rw [Finset.mem_biUnion]
      exact ⟨u, by simp [h2, h1], hg⟩
    · exact Finset.empty_subset _
    · intro g hg; apply Finset.mem_union_left; apply Finset.mem_union_right
      rw [Finset.mem_biUnion]
      refine ⟨u, ?_, hg⟩
      rcases F.cases u with e | e | ⟨e1, e2⟩
      · exact absurd e h3
      · exact absurd e h2
      · simp [e1, e2]
  have hval : ∀ u, I.v p (if u = Q then ∅ else if Resents U X p u then U.b u p else if u = R1 then
      U.b R1 p else if u = p then ∅ else U.a p u) ≤ I.v p (if u = Q then U.b Q p else
      if Resents U X p u then U.b u p else if u = p then ∅ else U.a p u) := by
    intro u
    by_cases h1 : u = Q
    · rw [if_pos h1, if_pos h1]; exact vmono_empty p _
    rw [if_neg h1, if_neg h1]
    by_cases h2 : Resents U X p u
    · rw [if_pos h2, if_pos h2]
    rw [if_neg h2, if_neg h2]
    by_cases h3 : u = R1
    · rw [if_pos h3, if_neg (by rw [h3]; exact F.hpR.symm), h3]
      exact (le_max_right _ _).trans (U.balanced p R1).1
    rw [if_neg h3]
  constructor
  · refine (bound_blocks hI p _ _ _ hT ?_ hTZ).trans hZ
    intro u
    rw [Finset.union_inter_distrib_right]
    by_cases h1 : u = Q
    · have e1 : U.b p Q ∩ I.graph.Eij p u = U.b p Q := by rw [h1]; exact Finset.inter_eq_left.2 (b_sub p Q)
      have e2 := F.asetP u
      rw [if_pos h1] at e2
      rw [e1, Finset.subset_empty.1 e2, Finset.union_empty, if_pos h1]
      exact (U.balanced p Q).2.trans (min_le_right _ _)
    · have e1 : U.b p Q ∩ I.graph.Eij p u = ∅ := inter_eq_empty_of_sub (b_sub p Q)
        ⟨fun e => h1 e.2, fun e => F.hpQ e.1⟩
      rw [e1, Finset.empty_union]
      exact (I.mono _ _ _ (F.asetP u)).trans (hval u)
  · refine (bound_blocks hI p _ _ _ hT ?_ hTZ).trans hZ
    intro u
    rw [Finset.union_inter_distrib_right]
    by_cases h3 : u = R1
    · have e1 : U.a p R1 ∩ I.graph.Eij p u = U.a p R1 := by
        rw [h3]; exact Finset.inter_eq_left.2 (a_sub p R1)
      have e2 : (Aset U (Y8 U.a U.b (Resents U X) p Q R1) p \ I.graph.Eij p R1) ∩ I.graph.Eij p u = ∅ := by
        rw [h3, Finset.eq_empty_iff_forall_notMem]; intro g hg
        rw [Finset.mem_inter, Finset.mem_sdiff] at hg; exact hg.1.2 hg.2
      rw [e1, e2, Finset.union_empty, h3, if_neg F.hQR.symm, if_neg F.hR, if_neg F.hpR.symm]
    · have e1 : U.a p R1 ∩ I.graph.Eij p u = ∅ := inter_eq_empty_of_sub (a_sub p R1)
        ⟨fun e => h3 e.2, fun e => F.hpR e.1⟩
      rw [e1, Finset.empty_union]
      have e2 : (Aset U (Y8 U.a U.b (Resents U X) p Q R1) p \ I.graph.Eij p R1) ∩ I.graph.Eij p u ⊆ Aset U (Y8 U.a U.b (Resents U X) p Q R1) p ∩ I.graph.Eij p u :=
        Finset.inter_subset_inter_right Finset.sdiff_subset
      refine (I.mono _ _ _ (e2.trans (F.asetP u))).trans ((le_of_eq ?_).trans (hval u))
      rw [if_neg h3]

lemma F8.H1r (hI : I.Cancelable) {h : Fin n} (hr : ¬ IsResented U X h) (hhp : h ≠ p)
    (hhR : h ≠ R1) :
    I.v h (U.b h Q ∪ Aset U (Y8 U.a U.b (Resents U X) p Q R1) h) ≤ I.v h ((Y8 U.a U.b (Resents U X) p Q R1) h) ∧
      I.v h (U.a h R1 ∪ (Aset U (Y8 U.a U.b (Resents U X) p Q R1) h \ I.graph.Eij h R1)) ≤ I.v h ((Y8 U.a U.b (Resents U X) p Q R1) h) := by
  have hhQ : h ≠ Q := F.rnotQ hr
  have hZ := F.dual1 h hr hhp hhR
  rw [← F.Yr hr hhp hhR] at hZ
  have hT : ∀ u, (if u = Q then U.b Q h else if u = h then ∅ else U.a h u) ⊆ I.graph.Eij h u := by
    intro u; split_ifs with h1 h2
    · rw [h1, Eij_comm]; exact b_sub Q h
    · exact Finset.empty_subset _
    · exact a_sub h u
  have hTZ : ∀ u, (if u = Q then U.b Q h else if u = h then ∅ else U.a h u) ⊆
      U.b Q h ∪ (Finset.univ.filter fun u => u ≠ h ∧ u ≠ Q).biUnion (U.a h) := by
    intro u; split_ifs with h1 h2
    · exact Finset.subset_union_left
    · exact Finset.empty_subset _
    · intro g hg; apply Finset.mem_union_right; rw [Finset.mem_biUnion]
      exact ⟨u, by simp [h1, h2], hg⟩
  have hval : ∀ u, I.v h (if u = Q then ∅ else if u = R1 then U.b R1 h else if u = h then ∅
      else U.a h u) ≤ I.v h (if u = Q then U.b Q h else if u = h then ∅ else U.a h u) := by
    intro u
    by_cases h1 : u = Q
    · rw [if_pos h1, if_pos h1]; exact vmono_empty h _
    rw [if_neg h1, if_neg h1]
    by_cases h3 : u = R1
    · rw [if_pos h3, if_neg (by rw [h3]; exact hhR.symm), h3]
      exact (le_max_right _ _).trans (U.balanced h R1).1
    rw [if_neg h3]
  constructor
  · refine (bound_blocks hI h _ _ _ hT ?_ hTZ).trans hZ
    intro u
    rw [Finset.union_inter_distrib_right]
    by_cases h1 : u = Q
    · have e1 : U.b h Q ∩ I.graph.Eij h u = U.b h Q := by rw [h1]; exact Finset.inter_eq_left.2 (b_sub h Q)
      have e2 := F.asetR hr hhp hhR u
      rw [if_pos h1] at e2
      rw [e1, Finset.subset_empty.1 e2, Finset.union_empty, if_pos h1]
      exact (U.balanced h Q).2.trans (min_le_right _ _)
    · have e1 : U.b h Q ∩ I.graph.Eij h u = ∅ := inter_eq_empty_of_sub (b_sub h Q)
        ⟨fun e => h1 e.2, fun e => hhQ e.1⟩
      rw [e1, Finset.empty_union]
      exact (I.mono _ _ _ (F.asetR hr hhp hhR u)).trans (hval u)
  · refine (bound_blocks hI h _ _ _ hT ?_ hTZ).trans hZ
    intro u
    rw [Finset.union_inter_distrib_right]
    by_cases h3 : u = R1
    · have e1 : U.a h R1 ∩ I.graph.Eij h u = U.a h R1 := by
        rw [h3]; exact Finset.inter_eq_left.2 (a_sub h R1)
      have e2 : (Aset U (Y8 U.a U.b (Resents U X) p Q R1) h \ I.graph.Eij h R1) ∩ I.graph.Eij h u = ∅ := by
        rw [h3, Finset.eq_empty_iff_forall_notMem]; intro g hg
        rw [Finset.mem_inter, Finset.mem_sdiff] at hg; exact hg.1.2 hg.2
      rw [e1, e2, Finset.union_empty, h3, if_neg F.hQR.symm, if_neg hhR.symm]
    · have e1 : U.a h R1 ∩ I.graph.Eij h u = ∅ := inter_eq_empty_of_sub (a_sub h R1)
        ⟨fun e => h3 e.2, fun e => hhR e.1⟩
      rw [e1, Finset.empty_union]
      have e2 : (Aset U (Y8 U.a U.b (Resents U X) p Q R1) h \ I.graph.Eij h R1) ∩ I.graph.Eij h u ⊆ Aset U (Y8 U.a U.b (Resents U X) p Q R1) h ∩ I.graph.Eij h u :=
        Finset.inter_subset_inter_right Finset.sdiff_subset
      refine (I.mono _ _ _ (e2.trans (F.asetR hr hhp hhR u))).trans ((le_of_eq ?_).trans (hval u))
      rw [if_neg h3]


lemma F8.R8_sub : U.b Q R1 ∪ U.a R1 p ∪
    (Finset.univ.filter fun y => Resents U X p y ∧ y ≠ Q).biUnion (U.a R1) ⊆ (Y8 U.a U.b (Resents U X) p Q R1) R1 := by
  apply Finset.union_subset (Finset.union_subset (sub_Y F.blk_R1Q) (sub_Y (F.blk_R1w F.hpQ)))
  intro g hg
  rw [Finset.mem_biUnion] at hg
  obtain ⟨z, hz, hgz⟩ := hg
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
  exact sub_Y (F.blk_R1w hz.2) hgz

omit F in
lemma Eij_same {Γ : Multigraph n m} {i x y : Fin n} {g : Fin m} (hx : g ∈ Γ.Eij i x)
    (hy : g ∈ Γ.Eij i y) : x = y := by
  rw [mem_Eij] at hx hy; rw [hx] at hy; exact Sym2.congr_right.1 hy

lemma F8.H2 (hI : I.Cancelable) : I.v R1 (U.a R1 Q ∪ Dset U (Y8 U.a U.b (Resents U X) p Q R1) R1) ≤ I.v R1 ((Y8 U.a U.b (Resents U X) p Q R1) R1) := by
  set W : Finset (Fin n) := Finset.univ.filter fun x => ¬ IsResented U X x ∧ x ≠ p ∧ x ≠ R1
    with hW
  set L8 := U.a R1 Q ∪ U.b p R1 ∪
      (Finset.univ.filter fun y => Resents U X p y ∧ y ≠ Q).biUnion (fun y => U.b y R1) with hL8
  set R8 := U.b Q R1 ∪ U.a R1 p ∪
      (Finset.univ.filter fun y => Resents U X p y ∧ y ≠ Q).biUnion (U.a R1) with hR8
  set Ss := W.biUnion (fun x => U.b x R1) with hSs
  set Sa := W.biUnion (U.a R1) with hSa
  have step1 : U.a R1 Q ∪ Dset U (Y8 U.a U.b (Resents U X) p Q R1) R1 ⊆ L8 ∪ Ss := by
    apply Finset.union_subset
    · exact Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
    · intro g hg
      unfold Dset at hg
      rw [Finset.mem_biUnion] at hg
      obtain ⟨h, hh, hgh⟩ := hg
      simp only [resentedSet, Finset.mem_filter, Finset.mem_univ, true_and] at hh
      obtain ⟨k, hk⟩ := hh
      rw [F.tres k h hk] at hk
      rcases F.resQ hk with e | ⟨e1, e2, e3⟩
      · rw [e] at hgh
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hgh))
      · apply Finset.mem_union_right; rw [Finset.mem_biUnion]
        exact ⟨h, by simp [W, e1, e2, e3], hgh⟩
  have hleS : I.v R1 Ss ≤ I.v R1 Sa := by
    apply block hI R1 W (fun x => I.graph.Eij R1 x)
    · intro x _; rw [Eij_comm]; exact b_sub x R1
    · intro x _; exact a_sub R1 x
    · intro x _ y _ hxy; apply Eij_disj; intro e; exact hxy (Sym2.congr_right.1 e)
    · intro x _; exact (le_max_right _ _).trans (U.balanced R1 x).1
  have hin1 : ∀ g ∈ L8 ∪ R8, ∃ x, x ∉ W ∧ g ∈ I.graph.Eij R1 x := by
    intro g hg
    have hQW : Q ∉ W := by simp [W]; intro h; exact absurd ⟨p, F.pQ⟩ h
    have hpW : p ∉ W := by simp [W]
    have hyW : ∀ y, Resents U X p y → y ∉ W := by
      intro y hy; simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      intro h; exact absurd ⟨p, hy⟩ h
    simp only [L8, R8, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and] at hg
    rcases hg with ((h | h) | ⟨y, hy, h⟩) | ((h | h) | ⟨y, hy, h⟩)
    · exact ⟨Q, hQW, a_sub R1 Q h⟩
    · exact ⟨p, hpW, by rw [Eij_comm]; exact b_sub p R1 h⟩
    · exact ⟨y, hyW y hy.1, by rw [Eij_comm]; exact b_sub y R1 h⟩
    · exact ⟨Q, hQW, by rw [Eij_comm]; exact b_sub Q R1 h⟩
    · exact ⟨p, hpW, a_sub R1 p h⟩
    · exact ⟨y, hyW y hy.1, a_sub R1 y h⟩
  have hin2 : ∀ g ∈ Ss ∪ Sa, ∃ x, x ∈ W ∧ g ∈ I.graph.Eij R1 x := by
    intro g hg
    simp only [Ss, Sa, Finset.mem_union, Finset.mem_biUnion] at hg
    rcases hg with ⟨x, hx, h⟩ | ⟨x, hx, h⟩
    · exact ⟨x, hx, by rw [Eij_comm]; exact b_sub x R1 h⟩
    · exact ⟨x, hx, a_sub R1 x h⟩
  have hdis : Disjoint (L8 ∪ R8) (Ss ∪ Sa) := by
    rw [Finset.disjoint_left]; intro g h1 h2
    obtain ⟨x, hx, gx⟩ := hin1 g h1
    obtain ⟨y, hy, gy⟩ := hin2 g h2
    exact hx (Eij_same gx gy ▸ hy)
  have step2 := observation_2_1 I.toFairDivisionInstance R1 (hI R1) L8 R8 Ss Sa F.e8 hleS hdis
  have step3 : R8 ∪ Sa ⊆ (Y8 U.a U.b (Resents U X) p Q R1) R1 := by
    apply Finset.union_subset F.R8_sub
    intro g hg
    simp only [Sa, Finset.mem_biUnion] at hg
    obtain ⟨x, hx, h⟩ := hg
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact sub_Y (F.blk_R1w (F.rnotQ hx.1)) h
  exact (I.mono _ _ _ step1).trans (step2.trans (I.mono _ _ _ step3))

/-- **Lemma E.8, core.** The allocation `X'` satisfies the hypotheses of Lemma E.7 with
`t = q`, `s = r_1`. -/
theorem F8.e7 (hI : I.Cancelable) : E7Hyp U (Y8 U.a U.b (Resents U X) p Q R1) Q R1 := by
  refine ⟨F.heightOne, F.tres, F.snr, F.hQR.symm, ?_, F.H2 hI, ?_⟩
  · intro h hh
    obtain ⟨k, hk⟩ := hh
    rw [F.tres k h hk] at hk
    rcases F.resQ hk with e | ⟨e1, e2, e3⟩
    · rw [e]; exact F.H1p hI
    · exact F.H1r hI e1 e2 e3
  · intro i _ hiR hiQ; exact Or.inl (F.H3 i hiR hiQ)

end Basic

end F8

end EFXMultigraph.ED


set_option autoImplicit false

open Classical

namespace EFXMultigraph.ED

open EFXMultigraph

variable {n m : ℕ}

lemma biUnion_range {ι : Type} [Fintype ι] (g : ι → Fin n) (P : Fin n → Prop) [DecidablePred P]
    (hP : ∀ x, P x ↔ ∃ j, x = g j) (f : Fin n → Finset (Fin m)) :
    (Finset.univ : Finset ι).biUnion (fun j => f (g j)) = (Finset.univ.filter P).biUnion f := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨j, hj⟩; exact ⟨g j, (hP _).2 ⟨j, rfl⟩, hj⟩
  · rintro ⟨y, hy, hx⟩; obtain ⟨j, rfl⟩ := (hP y).1 hy; exact ⟨j, hx⟩

section Tr

variable {I : MultigraphInstance n m} {U : UnitBundles I} {X : Alloc n m}
  {p : Fin n} {d : ℕ} {q : Fin (d + 1) → Fin n} {l : ℕ} {r : Fin l → Fin n}

lemma setup_r_iff (hS : CaseDSetup U X p d q l r) (x : Fin n) :
    (¬ IsResented U X x ∧ x ≠ p) ↔ ∃ j, x = r j := by
  obtain ⟨-, -, hqp, hrp, hqr, hcov, hres, -, -⟩ := hS
  constructor
  · rintro ⟨h1, h2⟩
    rcases hcov x with e | ⟨i, e⟩ | e
    · exact absurd e h2
    · exact absurd ⟨p, (hres p x).2 ⟨rfl, i, e⟩⟩ h1
    · exact e
  · rintro ⟨j, rfl⟩
    refine ⟨?_, hrp j⟩
    rintro ⟨k, hk⟩
    obtain ⟨-, i, e⟩ := (hres k (r j)).1 hk
    exact hqr i j e.symm

lemma setup_q_iff (hS : CaseDSetup U X p d q l r) (y : Fin n) :
    (Resents U X p y ∧ y ≠ q (Fin.last d)) ↔ ∃ i : Fin d, y = q i.castSucc := by
  obtain ⟨hqi, -, -, -, -, -, hres, -, -⟩ := hS
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨-, i, rfl⟩ := (hres p y).1 h1
    have hi : i ≠ Fin.last d := fun e => h2 (by rw [e])
    obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.2 hi
    exact ⟨i', rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨(hres p _).2 ⟨rfl, _, rfl⟩, fun e => (Fin.castSucc_lt_last i).ne (hqi e)⟩

theorem F8.of (hD : InMainCaseD U X) (hS : CaseDSetup U X p d q l r) (hl : 1 ≤ l)
    (h5 : CaseDE5Prop U X p d q l r) (hdual : CaseDDualExplicit U p d q l r)
    (h8 : ¬ CaseDE8Ineq U X p d q l r) : F8 U X p (q (Fin.last d)) (r ⟨0, hl⟩) := by
  have hS' := hS
  obtain ⟨hqi, hri, hqp, hrp, hqr, hcov, hres, hmP, hmQ⟩ := hS'
  have hrR := setup_r_iff hS
  have hqR := setup_q_iff hS
  refine ⟨hD.1.2, fun x y h => ((hres x y).1 h).1, (hres p _).2 ⟨rfl, _, rfl⟩, ?_, (hrp _).symm,
    ?_, fun x hx hxp => h5.1 x hx hxp, ?_, ?_, ?_, ?_⟩
  · exact ((hrR _).2 ⟨_, rfl⟩).1
  · intro y hy
    obtain ⟨-, i, rfl⟩ := (hres p y).1 hy
    exact hmP (Fin.le_last i)
  · obtain ⟨B, hB⟩ := exists_isChoose U (updateDAssign U X p (q (Fin.last d))) (q (Fin.last d))
    refine ⟨B, hB, ?_⟩
    have := ((h5.2 _ ⟨B, hB, rfl⟩).1 ⟨0, hl⟩).2
    rwa [Function.update_self] at this
  · intro x hx hxp hxR
    obtain ⟨j, rfl⟩ := (hrR x).1 ⟨hx, hxp⟩
    have hj : 1 ≤ j.val := by
      rcases Nat.eq_zero_or_pos j.val with e | e
      · exact absurd (congrArg r (Fin.ext e)) hxR
      · exact e
    exact hdual.1 j hj
  · have h := hdual.2
    rw [biUnion_range r _ hrR (U.a p), biUnion_range (fun i : Fin d => q i.castSucc) _ hqR
      (fun y => U.b y p)] at h
    exact h
  · simp only [CaseDE8Ineq, not_forall] at h8
    obtain ⟨j, hj, h⟩ := h8
    have e : j = ⟨0, hl⟩ := Fin.ext hj
    subst e
    rw [biUnion_range (fun i : Fin d => q i.castSucc) _ hqR (fun y => U.b y (r ⟨0, hl⟩)),
      biUnion_range (fun i : Fin d => q i.castSucc) _ hqR (U.a (r ⟨0, hl⟩))] at h
    exact le_of_not_gt h

end Tr

section Prog8

/-- The algorithm of Lemma E.8 for given `p, q, r_1`: read the resent relation, build `X'`,
read the resent relation of `X'`, run the dumping phase of Lemma E.7. -/
noncomputable def prog8 (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m))
    (X : Alloc n m) (p Q R1 : Fin n) : OracleProg n m (Alloc n m) :=
  OracleProg.bind (OracleProg.ask (L1 a X)) (fun w1 =>
    OracleProg.bind (OracleProg.ask (L1 a (Y8 a b (resW a X w1) p Q R1))) (fun w2 =>
      OracleProg.ret (dump Γ a b (Y8 a b (resW a X w1) p Q R1)
        (resW a (Y8 a b (resW a X w1) p Q R1) w2) Q R1)))

variable {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m)

lemma prog8_eval (p Q R1 : Fin n) : (prog8 I.graph U.a U.b X p Q R1).eval I.v =
    dump I.graph U.a U.b (Y8 U.a U.b (Resents U X) p Q R1)
      (Resents U (Y8 U.a U.b (Resents U X) p Q R1)) Q R1 := by
  simp only [prog8, OracleProg.eval_bind, OracleProg.eval_ask, OracleProg.eval_ret]
  rw [resW_eq, resW_eq]

lemma prog8_queries (p Q R1 : Fin n) :
    (prog8 I.graph U.a U.b X p Q R1).queries I.v = 2 * (n + n * n) := by
  simp only [prog8, OracleProg.queries_bind, OracleProg.queries_ask, OracleProg.queries_ret,
    OracleProg.eval_ask, L1_length]
  ring

end Prog8

theorem mainE8 :
    PolyTimeEFXFrom fun n m I U X =>
      InMainCaseD U X ∧ ∃ (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ)
        (r : Fin l → Fin n), CaseDSetup U X p d q l r ∧
          1 ≤ d ∧ 1 ≤ l ∧ CaseDE1Prop U X p d q ∧ CaseDE5Prop U X p d q l r ∧
          CaseDDualExplicit U p d q l r ∧ ¬ CaseDE8Ineq U X p d q l r := by
  have h4 : PolyTimeEFXFrom4 (fun n m I U X p Q R1 _ => F8 U X p Q R1) := by
    refine ⟨fun n m Γ a b X p Q R1 _ => prog8 Γ a b X p Q R1,
      2 * (Polynomial.X + Polynomial.X ^ 2), fun n m I U X p Q R1 _ hI hF => ⟨?_, ?_⟩⟩
    · rw [prog8_eval]; exact dump_efx hI (hF.e7 hI)
    · rw [prog8_queries]
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_pow,
        Polynomial.eval_ofNat]
      have h1 : n ≤ n + m := Nat.le_add_right n m
      have h2 : n * n ≤ (n + m) ^ 2 := by rw [sq]; exact Nat.mul_le_mul h1 h1
      omega
  refine (PolyTimeEFXFrom4.exists h4).mono ?_
  rintro n m I U X - ⟨hD, p, d, q, l, r, hS, -, hl, -, h5, hdual, h8⟩
  exact ⟨p, q (Fin.last d), r ⟨0, hl⟩, p, F8.of hD hS hl h5 hdual h8⟩

end EFXMultigraph.ED


open EFXMultigraph in
theorem solution :
    PolyTimeEFXFrom fun n m I U X =>
      InMainCaseD U X ∧ ∃ (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ)
        (r : Fin l → Fin n), CaseDSetup U X p d q l r ∧
          1 ≤ d ∧ 1 ≤ l ∧ CaseDE1Prop U X p d q ∧ CaseDE5Prop U X p d q l r ∧
          CaseDDualExplicit U p d q l r ∧ ¬ CaseDE8Ineq U X p d q l r :=
  EFXMultigraph.ED.mainE8
