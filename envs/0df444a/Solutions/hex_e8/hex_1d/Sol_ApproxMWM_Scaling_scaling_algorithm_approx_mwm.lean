-- Prove2me | solution 1 for ApproxMWM.Scaling.scaling_algorithm_approx_mwm
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:06:55.17557+00:00
-- url     : https://prove2.me/submissions/7673c27d-b39c-40d8-ac72-e792db86b3ec

import Mathlib
import Definitions.hex_a5.hex_8f.Def_ApproxMWM_Scaling_Property31

namespace ApproxMWM.Scaling.CE
open Finset
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

instance decIsRoot (Ω : Finset (Finset V)) (B : Finset V) : Decidable (IsRoot Ω B) :=
  inferInstanceAs (Decidable (B ∈ Ω ∧ ∀ B' ∈ Ω, B ⊆ B' → B' = B))

instance decIsLaminar (Ω : Finset (Finset V)) : Decidable (IsLaminar Ω) :=
  inferInstanceAs (Decidable (∀ B ∈ Ω, ∀ B' ∈ Ω, B ⊆ B' ∨ B' ⊆ B ∨ Disjoint B B'))

instance decIsFree (M : Finset (Sym2 V)) (v : V) : Decidable (IsFree M v) :=
  inferInstanceAs (Decidable (¬ ∃ e ∈ M, v ∈ e))

/-- computable version of `node` -/
def cnode (Ω : Finset (Finset V)) (v : V) : Finset V :=
  if ∃ B ∈ Ω, IsRoot Ω B ∧ v ∈ B then (Ω.filter (fun B => IsRoot Ω B ∧ v ∈ B)).sup id else {v}

theorem node_eq_cnode {Ω : Finset (Finset V)} (hL : IsLaminar Ω) : node Ω = cnode Ω := by
  funext v
  have uniq : ∀ B B', IsRoot Ω B → IsRoot Ω B' → v ∈ B → v ∈ B' → B = B' := by
    intro B B' hB hB' hv hv'
    rcases hL B hB.1 B' hB'.1 with h | h | h
    · exact (hB.2 B' hB'.1 h).symm
    · exact hB'.2 B hB.1 h
    · exact absurd (Finset.disjoint_left.1 h hv) (by simpa using hv')
  unfold node cnode
  by_cases h : ∃ B, IsRoot Ω B ∧ v ∈ B
  · rw [dif_pos h, if_pos ⟨h.choose, h.choose_spec.1.1, h.choose_spec⟩]
    have hf : Ω.filter (fun B => IsRoot Ω B ∧ v ∈ B) = {h.choose} := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨-, hB, hv⟩; exact uniq _ _ hB h.choose_spec.1 hv h.choose_spec.2
      · rintro rfl; exact ⟨h.choose_spec.1.1, h.choose_spec⟩
    rw [hf, Finset.sup_singleton]; rfl
  · rw [dif_neg h, if_neg]
    rintro ⟨B, -, hB⟩; exact h ⟨B, hB⟩

/-! Path predicates with an abstract node function. -/

def pathN (nd : V → Finset V) (r : V) (es : List (V × V)) : List (Finset V) :=
  nd r :: es.map (fun q => nd q.2)

def endN (nd : V → Finset V) (r : V) (es : List (V × V)) : Finset V :=
  (pathN nd r es).getLast (by simp [pathN])

def AltC (nd : V → Finset V) (E : Sym2 V → Prop) (M : Finset (Sym2 V)) (r : V)
    (es : List (V × V)) : Prop :=
  (∀ q ∈ es, E s(q.1, q.2) ∧ nd q.1 ≠ nd q.2) ∧
  (∀ q ∈ es.head?, nd q.1 = nd r) ∧
  es.IsChain (fun q q' => nd q.2 = nd q'.1 ∧ (s(q.1, q.2) ∈ M ↔ s(q'.1, q'.2) ∉ M)) ∧
  (pathN nd r es).Nodup

def AltF (nd : V → Finset V) (E : Sym2 V → Prop) (M : Finset (Sym2 V)) (r : V)
    (es : List (V × V)) : Prop :=
  IsFree M r ∧ AltC nd E M r es ∧ ∀ q ∈ es.head?, s(q.1, q.2) ∉ M

def AugTail (nd : V → Finset V) (M : Finset (Sym2 V)) (r : V) (es : List (V × V)) : Prop :=
  es ≠ [] ∧ ∃ t, IsFree M t ∧ nd t = endN nd r es

instance (nd : V → Finset V) (E : Sym2 V → Prop) [DecidablePred E] (M) (r) (es) :
    Decidable (AltC nd E M r es) := by unfold AltC; infer_instance
instance (nd : V → Finset V) (E : Sym2 V → Prop) [DecidablePred E] (M) (r) (es) :
    Decidable (AltF nd E M r es) := by unfold AltF; infer_instance
instance (nd : V → Finset V) (M) (r) (es) :
    Decidable (AugTail nd M r es) := by unfold AugTail; infer_instance

theorem isAltPathFromFree_iff (Ω : Finset (Finset V)) (E) (M) (r) (es) :
    IsAltPathFromFree Ω E M r es ↔ AltF (node Ω) E M r es := Iff.rfl

theorem isAugPathC_iff (Ω : Finset (Finset V)) (E) (M) (r) (es) :
    IsAugPathC Ω E M r es ↔ AltF (node Ω) E M r es ∧ AugTail (node Ω) M r es := by
  unfold IsAugPathC AugTail endN endNode pathN pathNodes; tauto

theorem altF_prefix {nd : V → Finset V} {E M r} {es : List (V × V)} {q : V × V}
    (h : AltF nd E M r (es ++ [q])) : AltF nd E M r es := by
  obtain ⟨h1, ⟨h2, h3, h4, h5⟩, h6⟩ := h
  refine ⟨h1, ⟨fun x hx => h2 x (by simp [hx]), ?_, h4.left_of_append, ?_⟩, ?_⟩
  · intro x hx
    cases es with
    | nil => simp at hx
    | cons a l => exact h3 x (by simpa using hx)
  · unfold pathN at h5 ⊢
    refine h5.sublist ?_
    simp only [List.map_append]
    exact (List.sublist_append_left _ _).cons_cons _
  · intro x hx
    cases es with
    | nil => simp at hx
    | cons a l => exact h6 x (by simpa using hx)

theorem altF_length {nd : V → Finset V} {E M r} {es : List (V × V)}
    (h : AltF nd E M r es) : es.length < Fintype.card (Finset V) := by
  have := h.2.1.2.2.2.length_le_card
  simp only [pathN, List.length_cons, List.length_map] at this; omega

/-! Enumeration of lists satisfying a prefix-closed predicate. -/

section Enum
variable {α : Type*} (ok : List α → Prop) [DecidablePred ok] (D : List α)

def levE : ℕ → List (List α)
  | 0 => if ok [] then [[]] else []
  | n + 1 => (levE n).flatMap (fun l => (D.filter (fun q => decide (ok (l ++ [q])))).map
      (fun q => l ++ [q]))

theorem mem_levE_sound : ∀ n l, l ∈ levE ok D n → ok l
  | 0, l, h => by
      unfold levE at h; split_ifs at h with h0
      · simp at h; subst h; exact h0
      · simp at h
  | n + 1, l, h => by
      unfold levE at h
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at h
      obtain ⟨l', -, q, ⟨-, hq⟩, rfl⟩ := h
      exact hq

theorem mem_levE_complete (hpre : ∀ l q, ok (l ++ [q]) → ok l) (hD : ∀ x, x ∈ D) :
    ∀ l, ok l → l ∈ levE ok D l.length := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro h; simp [levE, h]
  | append_singleton l q ih =>
      intro h
      simp only [List.length_append, List.length_singleton]
      unfold levE
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨l, ih (hpre _ _ h), q, ⟨hD q, h⟩, rfl⟩

def allE (n : ℕ) : List (List α) := (List.range n).flatMap (levE ok D)

theorem mem_allE_iff (hpre : ∀ l q, ok (l ++ [q]) → ok l) (hD : ∀ x, x ∈ D) (n : ℕ)
    (hlen : ∀ l, ok l → l.length < n) (l : List α) : l ∈ allE ok D n ↔ ok l := by
  unfold allE
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨k, -, hk⟩; exact mem_levE_sound ok D k l hk
  · intro h; exact ⟨l.length, hlen l h, mem_levE_complete ok D hpre hD l h⟩

end Enum

/-- all alternating paths from free vertices -/
def allAlt (vs : List V) (nd : V → Finset V) (E : Sym2 V → Prop) [DecidablePred E]
    (M : Finset (Sym2 V)) : List (V × List (V × V)) :=
  vs.flatMap (fun r => (allE (AltF nd E M r) (vs.flatMap (fun a => vs.map (fun b => (a, b))))
    (Fintype.card (Finset V))).map (fun es => (r, es)))

theorem mem_allAlt_iff (vs : List V) (hvs : ∀ v, v ∈ vs) (nd : V → Finset V)
    (E : Sym2 V → Prop) [DecidablePred E] (M : Finset (Sym2 V)) (r : V) (es : List (V × V)) :
    (r, es) ∈ allAlt vs nd E M ↔ AltF nd E M r es := by
  unfold allAlt
  simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨r', -, es', hes', rfl, rfl⟩
    exact (mem_allE_iff _ _ (fun l q h => altF_prefix (nd := nd) (E := E) (M := M) (r := r') h) (by simp [hvs]) _
      (fun l h => altF_length h) es').1 hes'
  · intro h
    exact ⟨r, hvs r, es, (mem_allE_iff _ _ (fun l q h => altF_prefix (nd := nd) (E := E) (M := M) (r := r) h) (by simp [hvs]) _
      (fun l h => altF_length h) es).2 h, rfl, rfl⟩

end ApproxMWM.Scaling.CE

namespace ApproxMWM.Scaling.CE
open Finset
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

structure Tab (V : Type*) where
  M : Finset (Sym2 V)
  Ω : Finset (Finset V)
  EB : Finset V → Finset (Sym2 V)
  y : V → ℤ
  z : Finset V → ℤ
  yfree : ℤ

def Matches (u : ℝ) (s : State V) (T : Tab V) : Prop :=
  s.M = T.M ∧ s.Ω = T.Ω ∧ s.EB = T.EB ∧ s.y = (fun v => (T.y v : ℝ) * u) ∧
    s.z = (fun B => (T.z B : ℝ) * u) ∧ s.yfree = (T.yfree : ℝ) * u

def yzI (T : Tab V) (e : Sym2 V) : ℤ :=
  Sym2.lift ⟨fun a b => T.y a + T.y b, fun _ _ => add_comm _ _⟩ e +
    ∑ B ∈ (univ : Finset (Finset V)).filter (fun B => Odd B.card ∧ e ∈ B.sym2), T.z B

theorem yz_eq {u : ℝ} {s : State V} {T : Tab V} (hm : Matches u s T) (e : Sym2 V) :
    yz s.y s.z e = (yzI T e : ℝ) * u := by
  obtain ⟨-, -, -, hy, hz, -⟩ := hm
  rw [hy, hz]
  unfold yz yzI
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.lift_mk, Int.cast_add, Int.cast_sum, add_mul, Finset.sum_mul]

def celig (G : SimpleGraph V) [DecidableRel G.Adj] (wI : Sym2 V → ℤ) (dI : ℤ) (T : Tab V)
    (e : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧ ((∃ B ∈ T.Ω, e ∈ T.EB B) ∨ (e ∉ T.M ∧ yzI T e = wI e - dI) ∨
    (e ∈ T.M ∧ 0 ≤ yzI T e - wI e ∧ (yzI T e - wI e) % dI = 0))

instance (G : SimpleGraph V) [DecidableRel G.Adj] (wI : Sym2 V → ℤ) (dI : ℤ) (T : Tab V) :
    DecidablePred (celig G wI dI T) := fun e => by unfold celig; infer_instance

theorem real_unit_eq {u : ℝ} (hu : 0 < u) (a b c : ℤ) :
    ((a : ℝ) * u = (b : ℝ) * u - (c : ℝ) * u) ↔ a = b - c := by
  rw [← sub_mul, mul_left_inj' hu.ne']; exact_mod_cast Iff.rfl

theorem real_unit_mult {u : ℝ} (hu : 0 < u) (a b d : ℤ) (hd : 0 < d) :
    (∃ k : ℕ, (a : ℝ) * u - (b : ℝ) * u = (k : ℝ) * ((d : ℝ) * u)) ↔
      (0 ≤ a - b ∧ (a - b) % d = 0) := by
  constructor
  · rintro ⟨k, hk⟩
    have : ((a - b : ℤ) : ℝ) = ((k * d : ℤ) : ℝ) := by
      push_cast; have := hu.ne'; field_simp at hk ⊢; linarith
    have h2 : a - b = k * d := by exact_mod_cast this
    rw [h2]; exact ⟨by positivity, by simp⟩
  · rintro ⟨h0, h1⟩
    obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero h1
    have hm0 : 0 ≤ m := by
      by_contra hneg; push Not at hneg; nlinarith
    refine ⟨m.toNat, ?_⟩
    have : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm0
    rw [this, ← sub_mul]
    have : ((a : ℝ) - b) = (d : ℝ) * m := by exact_mod_cast hm
    rw [this]; ring

theorem elig_eq (P : Params) (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℕ)
    (i : ℕ) {u : ℝ} (hu : 0 < u) {dI : ℤ} (hd : P.δ i = (dI : ℝ) * u) (hdpos : 0 < dI)
    {wI : Sym2 V → ℤ} (hw : ∀ e, truncW P w i e = (wI e : ℝ) * u)
    (hsc : ∀ e, i ≤ scaleOf P w e + P.g) {s : State V} {T : Tab V} (hm : Matches u s T) :
    elig310 P G w i s = celig G wI dI T := by
  funext e
  apply propext
  unfold elig310 celig
  rw [yz_eq hm, hw, hd, hm.1, hm.2.1, hm.2.2.1, real_unit_eq hu, real_unit_mult hu _ _ _ hdpos]
  simp only [hsc, and_true]

/-! Lift and augmenting path in `G`. -/

def LiftN (nd : V → Finset V) (EB : Finset V → Finset (Sym2 V)) (es : List (V × V))
    (p : List V) : Prop :=
  (∀ e ∈ pathEdges p, (∃ q ∈ es, e = s(q.1, q.2)) ∨
      ∃ x x', e = s(x, x') ∧ nd x = nd x' ∧ e ∈ EB (nd x)) ∧
  ∀ q ∈ es, s(q.1, q.2) ∈ pathEdges p

instance (nd : V → Finset V) (EB) (es) (p) : Decidable (LiftN nd EB es p) := by
  unfold LiftN; infer_instance

instance (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (Sym2 V)) (p : List V) :
    Decidable (IsAugPathG G M p) := by unfold IsAugPathG; infer_instance

theorem isLift_iff (Ω : Finset (Finset V)) (EB) (es) (p) :
    IsLift Ω EB es p ↔ LiftN (node Ω) EB es p := Iff.rfl

/-! Blossom witnesses. -/

structure BW (V : Type*) where
  B : Finset V
  As : List (Finset V)
  as : List V
  bs : List V
  d : V

def BlossomOK (G : SimpleGraph V) [DecidableRel G.Adj] (cyc : Sym2 V → Prop)
    (isChild : Finset V → Prop) (ceb : Finset V → Finset (Sym2 V)) (b : BW V)
    (EBB : Finset (Sym2 V)) : Prop :=
  b.as.length = b.As.length ∧ b.bs.length = b.As.length ∧ Even (b.As.length - 1) ∧
  3 ≤ b.As.length ∧ (∀ A ∈ b.As, isChild A) ∧
  (∀ i < b.As.length, ∀ j < b.As.length, i ≠ j → Disjoint (b.As.getD i ∅) (b.As.getD j ∅)) ∧
  (∀ i < b.As.length, b.as.getD i b.d ∈ b.As.getD i ∅ ∧
      b.bs.getD i b.d ∈ b.As.getD ((i + 1) % b.As.length) ∅ ∧
      G.Adj (b.as.getD i b.d) (b.bs.getD i b.d) ∧ cyc s(b.as.getD i b.d, b.bs.getD i b.d)) ∧
  (∀ v, v ∈ b.B ↔ ∃ A ∈ b.As, v ∈ A) ∧
  (∀ e, e ∈ EBB ↔ (∃ A ∈ b.As, e ∈ ceb A) ∨
      ∃ i < b.As.length, e = s(b.as.getD i b.d, b.bs.getD i b.d))

instance (G : SimpleGraph V) [DecidableRel G.Adj] (cyc : Sym2 V → Prop) [DecidablePred cyc]
    (isChild : Finset V → Prop) [DecidablePred isChild] (ceb) (b : BW V) (EBB) :
    Decidable (BlossomOK G cyc isChild ceb b EBB) := by unfold BlossomOK; infer_instance

theorem blossomOK_sound (G : SimpleGraph V) [DecidableRel G.Adj] (cyc : Sym2 V → Prop)
    (isChild : Finset V → Prop) (ceb : Finset V → Finset (Sym2 V)) (b : BW V)
    (EBB : Finset (Sym2 V)) (h : BlossomOK G cyc isChild ceb b EBB) :
    IsBlossomOver G cyc isChild ceb b.B EBB := by
  obtain ⟨ha, hb, hev, h3, hch, hdis, hcyc, hB, hE⟩ := h
  set n := b.As.length with hn
  have hn1 : n - 1 + 1 = n := by omega
  refine ⟨n - 1, fun i => b.As.getD i ∅, fun i => b.as.getD i b.d, fun i => b.bs.getD i b.d,
    hev, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    apply hch
    have : (i : ℕ) < n := by omega
    show b.As.getD (i : ℕ) ∅ ∈ b.As
    rw [List.getD_eq_getElem _ _ this]; exact List.getElem_mem this
  · intro i j hij
    exact hdis i (by omega) j (by omega) (fun h => hij (Fin.ext h))
  · intro i
    have hi : (i : ℕ) < n := by omega
    obtain ⟨h1, h2, h3', h4⟩ := hcyc i hi
    refine ⟨h1, ?_, h3', h4⟩
    have key : ∀ (m : ℕ) (j : Fin (m+1)), 1 ≤ m → ((j+1 : Fin (m+1)) : ℕ) = ((j:ℕ) + 1) % (m+1) := by
      intro m j hm
      rw [Fin.val_add]
      congr 1
      simp [Nat.mod_eq_of_lt (show 1 < m + 1 by omega)]
    show b.bs.getD i b.d ∈ b.As.getD ((i + 1 : Fin (n - 1 + 1)) : ℕ) ∅
    rw [key (n - 1) i (by omega)]
    simp only [hn1]; exact h2
  · ext v
    rw [hB v]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨A, hA, hv⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hA
      exact ⟨⟨k, by omega⟩, by show _ ∈ b.As.getD k ∅; rw [List.getD_eq_getElem _ _ hk]; exact hv⟩
    · rintro ⟨i, hv⟩
      have : (i : ℕ) < n := by omega
      have h' : _ ∈ b.As.getD (i : ℕ) ∅ := hv
      rw [List.getD_eq_getElem _ _ this] at h'
      exact ⟨_, List.getElem_mem this, h'⟩
  · ext e
    rw [hE e]
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    apply or_congr
    · constructor
      · rintro ⟨A, hA, he⟩
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hA
        exact ⟨⟨k, by omega⟩, by show _ ∈ ceb (b.As.getD k ∅); rw [List.getD_eq_getElem _ _ hk]; exact he⟩
      · rintro ⟨i, he⟩
        have : (i : ℕ) < n := by omega
        have h' : _ ∈ ceb (b.As.getD (i : ℕ) ∅) := he
        rw [List.getD_eq_getElem _ _ this] at h'
        exact ⟨_, List.getElem_mem this, h'⟩
    · constructor
      · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, by omega⟩, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨i, by omega, rfl⟩

end ApproxMWM.Scaling.CE

namespace ApproxMWM.Scaling.CE
open Finset
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
noncomputable def augSt (s : State V) (Ψ : List (V × List (V × V) × List V)) (i : ℕ) :
    State V :=
  { s with
      M := (s.M \ (Ψ.flatMap (fun π => pathEdges π.2.2)).toFinset) ∪
        ((Ψ.flatMap (fun π => pathEdges π.2.2)).toFinset \ s.M)
      entered := fun e =>
        if e ∈ (s.M \ (Ψ.flatMap (fun π => pathEdges π.2.2)).toFinset) ∪
            ((Ψ.flatMap (fun π => pathEdges π.2.2)).toFinset \ s.M) ∧ e ∉ s.tight
        then i else s.entered e }

open Classical in
noncomputable def shrinkSt (s : State V) (Ω' : Finset (Finset V))
    (EB' : Finset V → Finset (Sym2 V)) (i : ℕ) : State V :=
  { s with
      Ω := s.Ω ∪ Ω'
      EB := EB'
      z := fun B => if B ∈ Ω' then 0 else s.z B
      entered := fun e =>
        if e ∈ blossomEdges (s.Ω ∪ Ω') EB' ∧ e ∉ s.tight then i else s.entered e }

noncomputable def nextSt (u : ℝ) (s : State V) (T' : Tab V) (Ψ : List (V × List (V × V) × List V))
    (Ω' : Finset (Finset V)) (EB' : Finset V → Finset (Sym2 V)) (i : ℕ) : State V where
  M := T'.M
  Ω := T'.Ω
  EB := T'.EB
  y := fun v => (T'.y v : ℝ) * u
  z := fun B => (T'.z B : ℝ) * u
  entered := (shrinkSt (augSt s Ψ i) Ω' EB' i).entered
  yfree := (T'.yfree : ℝ) * u

theorem matches_next (u : ℝ) (s : State V) (T' : Tab V) (Ψ) (Ω') (EB') (i : ℕ) :
    Matches u (nextSt u s T' Ψ Ω' EB' i) T' := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def augM (M : Finset (Sym2 V)) (Ψ : List (V × List (V × V) × List V)) : Finset (Sym2 V) :=
  (M \ (Ψ.flatMap (fun π => pathEdges π.2.2)).toFinset) ∪
    ((Ψ.flatMap (fun π => pathEdges π.2.2)).toFinset \ M)

def zAfter (Ω : Finset (Finset V)) (z : Finset V → ℤ) (Ω' : Finset (Finset V))
    (Sout Sin : Finset V) (dI : ℤ) (B : Finset V) : ℤ :=
  if IsRoot (Ω ∪ Ω') B ∧ B ⊆ Sout then (if B ∈ Ω' then 0 else z B) + dI
  else if IsRoot (Ω ∪ Ω') B ∧ B ⊆ Sin then (if B ∈ Ω' then 0 else z B) - dI
  else (if B ∈ Ω' then 0 else z B)

def tabM (T : Tab V) (M : Finset (Sym2 V)) : Tab V :=
  { M := M, Ω := T.Ω, EB := T.EB, y := T.y, z := T.z, yfree := T.yfree }

def CheckIter (G : SimpleGraph V) [DecidableRel G.Adj] (wI : Sym2 V → ℤ) (dI hI : ℤ)
    (vs : List V) (T : Tab V) (Ψ : List (V × List (V × V) × List V)) (Ω' : Finset (Finset V))
    (EB' : Finset V → Finset (Sym2 V)) (bw : List (BW V)) (Sout Sin : Finset V) (T' : Tab V)
    (NT : V → Finset V) (EL₀ EL₁ : List (Sym2 V)) (A₀ A₁ : List (V × List (V × V))) : Prop :=
  dI = 2 * hI ∧ IsLaminar T.Ω ∧
  (∀ v, NT v = cnode T.Ω v) ∧
  (∀ e, e ∈ EL₀ ↔ celig G wI dI T e) ∧
  (∀ e, e ∈ EL₁ ↔ celig G wI dI (tabM T (augM T.M Ψ)) e) ∧
  (∀ p ∈ A₀, AltF NT (· ∈ EL₀) T.M p.1 p.2) ∧
  (∀ p ∈ allAlt vs NT (· ∈ EL₀) T.M, p ∈ A₀) ∧
  (∀ p ∈ A₁, AltF NT (· ∈ EL₁) (augM T.M Ψ) p.1 p.2) ∧
  (∀ p ∈ allAlt vs NT (· ∈ EL₁) (augM T.M Ψ), p ∈ A₁) ∧
  (∀ π ∈ Ψ, AltF NT (· ∈ EL₀) T.M π.1 π.2.1 ∧ AugTail NT T.M π.1 π.2.1 ∧
     LiftN NT T.EB π.2.1 π.2.2 ∧ IsAugPathG G T.M π.2.2) ∧
  Ψ.Pairwise (fun π π' => ∀ X ∈ pathN NT π.1 π.2.1, X ∉ pathN NT π'.1 π'.2.1) ∧
  (∀ p ∈ A₀, AugTail NT T.M p.1 p.2 →
     ∃ π ∈ Ψ, ∃ X ∈ pathN NT p.1 p.2, X ∈ pathN NT π.1 π.2.1) ∧
  (∀ v, v ∈ Sout ↔ ∃ p ∈ A₁, Even p.2.length ∧ endN NT p.1 p.2 = NT v) ∧
  (∀ v, v ∈ Sin ↔ v ∉ Sout ∧ ∃ p ∈ A₁, Odd p.2.length ∧ endN NT p.1 p.2 = NT v) ∧
  Disjoint Ω' T.Ω ∧ (∀ B ∈ T.Ω, EB' B = T.EB B) ∧
  (∀ B ∈ Ω', B ⊆ Sout ∧
    (∃ b ∈ bw, b.B = B ∧ BlossomOK G (· ∈ EL₁) (fun A => (∃ v, A = NT v) ∨ A ∈ Ω')
        (childEB (T.Ω ∪ Ω') EB') b (EB' B)) ∧
    2 * (augM T.M Ψ ∩ EB' B).card + 1 = B.card) ∧
  IsLaminar (T.Ω ∪ Ω') ∧
  (∀ a b : V, s(a, b) ∈ EL₁ → s(a, b) ∉ augM T.M Ψ → NT a ≠ NT b → a ∈ Sout → b ∈ Sout →
      ∃ B ∈ Ω', a ∈ B ∧ b ∈ B) ∧
  T'.M = augM T.M Ψ ∧ (∀ B, T'.EB B = EB' B) ∧
  (∀ v, T'.y v = if v ∈ Sout then T.y v - hI else if v ∈ Sin then T.y v + hI else T.y v) ∧
  (∀ B, T'.z B = zAfter T.Ω T.z Ω' Sout Sin dI B) ∧
  T'.Ω = (T.Ω ∪ Ω').filter (fun B => ∃ B' ∈ T.Ω ∪ Ω', B ⊆ B' ∧ zAfter T.Ω T.z Ω' Sout Sin dI B' ≠ 0) ∧
  T'.yfree = T.yfree - hI

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
instance (G : SimpleGraph V) [DecidableRel G.Adj] (wI : Sym2 V → ℤ) (dI hI : ℤ)
    (vs : List V) (T : Tab V) (Ψ) (Ω') (EB') (bw) (Sout Sin) (T') (NT) (EL₀ EL₁) (A₀ A₁) :
    Decidable (CheckIter G wI dI hI vs T Ψ Ω' EB' bw Sout Sin T' NT EL₀ EL₁ A₀ A₁) := by
  unfold CheckIter; infer_instance

theorem endNode_eq (Ω : Finset (Finset V)) (r : V) (es : List (V × V)) :
    endNode Ω r es = endN (node Ω) r es := rfl

theorem allAlt_eq_iff {vs : List V} (hvs : ∀ v, v ∈ vs) {NT : V → Finset V}
    {E : Sym2 V → Prop} [DecidablePred E] {M : Finset (Sym2 V)} {A : List (V × List (V × V))}
    (h1 : ∀ p ∈ A, AltF NT E M p.1 p.2) (h2 : ∀ p ∈ allAlt vs NT E M, p ∈ A) (r es) :
    AltF NT E M r es ↔ (r, es) ∈ A := by
  constructor
  · intro h; exact h2 _ ((mem_allAlt_iff vs hvs NT E M r es).2 h)
  · intro h; exact h1 _ h

theorem iter_sound (P : Params) (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℕ)
    (i : ℕ) {u : ℝ} (hu : 0 < u) {dI hI : ℤ} (hd : P.δ i = (dI : ℝ) * u)
    {wI : Sym2 V → ℤ} (hw : ∀ e, truncW P w i e = (wI e : ℝ) * u)
    (hsc : ∀ e, i ≤ scaleOf P w e + P.g) {vs : List V} (hvs : ∀ v, v ∈ vs)
    {s : State V} {T : Tab V} (hm : Matches u s T)
    {Ψ : List (V × List (V × V) × List V)} {Ω' : Finset (Finset V)}
    {EB' : Finset V → Finset (Sym2 V)} {bw : List (BW V)} {Sout Sin : Finset V} {T' : Tab V}
    {NT : V → Finset V} {EL₀ EL₁ : List (Sym2 V)} {A₀ A₁ : List (V × List (V × V))}
    (hc : CheckIter G wI dI hI vs T Ψ Ω' EB' bw Sout Sin T' NT EL₀ EL₁ A₀ A₁) :
    Iter P G (elig310 P G w) i s (nextSt u s T' Ψ Ω' EB' i) := by
  obtain ⟨hdh, hlam, hNT, hEL₀, hEL₁, hA₀s, hA₀c, hA₁s, hA₁c, hΨ, hpw, hmax, hSout, hSin,
    hdisj, hEBag, hnew, hlam2, hmaxS, hTM, hTEB, hTy, hTz, hTΩ, hTyf⟩ := hc
  obtain ⟨hmM, hmΩ, hmEB, hmy, hmz, hmyf⟩ := hm
  have hδpos : 0 < P.δ i := by
    unfold Params.δ Params.eps' Params.N; positivity
  have hdpos : 0 < dI := by
    have : (0 : ℝ) < (dI : ℝ) * u := hd ▸ hδpos
    have : (0 : ℝ) < dI := pos_of_mul_pos_left this hu.le
    exact_mod_cast this
  have hn : node T.Ω = NT := by
    rw [node_eq_cnode hlam]; funext v; exact (hNT v).symm
  have hm0 : Matches u s T := ⟨hmM, hmΩ, hmEB, hmy, hmz, hmyf⟩
  have hE : elig310 P G w i s = fun e => e ∈ EL₀ := by
    rw [elig_eq P G w i hu hd hdpos hw hsc hm0]; funext e; exact propext (hEL₀ e).symm
  set s₁ := augSt s Ψ i with hs₁
  have hs₁M : s₁.M = augM T.M Ψ := by rw [hs₁, augSt, hmM]; rfl
  have hs₁Ω : s₁.Ω = T.Ω := by rw [hs₁, augSt, hmΩ]
  have hs₁EB : s₁.EB = T.EB := by rw [hs₁, augSt, hmEB]
  have hm₁ : Matches u s₁ (tabM T (augM T.M Ψ)) :=
    ⟨hs₁M, hs₁Ω, hs₁EB, by rw [hs₁, augSt, hmy]; rfl, by rw [hs₁, augSt, hmz]; rfl,
      by rw [hs₁, augSt, hmyf]; rfl⟩
  have hE₁ : elig310 P G w i s₁ = fun e => e ∈ EL₁ := by
    rw [elig_eq P G w i hu hd hdpos hw hsc hm₁]; funext e; exact propext (hEL₁ e).symm
  have hA₀ := allAlt_eq_iff hvs hA₀s hA₀c
  have hA₁ := allAlt_eq_iff hvs hA₁s hA₁c
  have hVout : VoutHat s₁.Ω (elig310 P G w i s₁) s₁.M = ↑Sout := by
    ext v
    simp only [VoutHat, Set.mem_ofPred_eq, Finset.mem_coe]
    rw [hSout v, hE₁, hs₁Ω, hs₁M]
    simp only [isAltPathFromFree_iff, endNode_eq, hn]
    constructor
    · rintro ⟨r, es, h1, h2, h3⟩
      exact ⟨(r, es), (hA₁ r es).1 h1, h2, h3⟩
    · rintro ⟨⟨r, es⟩, h1, h2, h3⟩
      exact ⟨r, es, (hA₁ r es).2 h1, h2, h3⟩
  have hVin : VinHat s₁.Ω (elig310 P G w i s₁) s₁.M = ↑Sin := by
    ext v
    simp only [VinHat, Set.mem_ofPred_eq, Finset.mem_coe]
    rw [hVout, hSin v, hE₁, hs₁Ω, hs₁M]
    simp only [isAltPathFromFree_iff, endNode_eq, hn, Finset.mem_coe]
    constructor
    · rintro ⟨hv, r, es, h1, h2, h3⟩
      exact ⟨hv, (r, es), (hA₁ r es).1 h1, h2, h3⟩
    · rintro ⟨hv, ⟨r, es⟩, h1, h2, h3⟩
      exact ⟨hv, r, es, (hA₁ r es).2 h1, h2, h3⟩
  refine ⟨s₁, shrinkSt s₁ Ω' EB' i, ?_, ?_, ?_⟩
  · -- Augment
    refine ⟨Ψ, ?_, ?_, ?_, rfl⟩
    · intro π hπ
      obtain ⟨h1, h2, h3, h4⟩ := hΨ π hπ
      rw [isAugPathC_iff, isLift_iff, hE, hmΩ, hmM, hmEB, hn]
      exact ⟨⟨h1, h2⟩, h3, h4⟩
    · rw [hmΩ]
      simpa only [pathNodes, hn, pathN] using hpw
    · intro r es hres
      rw [isAugPathC_iff, hE, hmΩ, hmM, hn] at hres
      obtain ⟨π, hπ, X, hX1, hX2⟩ := hmax (r, es) ((hA₀ r es).1 hres.1) hres.2
      have e1 : ∀ r es, pathNodes T.Ω r es = pathN NT r es := by intro r es; rw [← hn]; rfl
      rw [hmΩ]; simp only [e1]
      exact ⟨π, hπ, X, hX1, hX2⟩
  · -- Shrink
    refine ⟨Ω', EB', ?_, ?_, ?_, ?_, ?_, rfl⟩
    · rw [hs₁Ω]; exact hdisj
    · rw [hs₁Ω, hs₁EB]; exact hEBag
    · intro B hB
      obtain ⟨h1, ⟨b, -, hbB, hbok⟩, h3⟩ := hnew B hB
      refine ⟨?_, ?_, ?_⟩
      · rw [hVout]; exact_mod_cast h1
      · rw [hE₁, hs₁Ω, hn, ← hbB]
        exact blossomOK_sound G _ _ _ b _ (hbB ▸ hbok)
      · rw [hs₁M]; exact h3
    · rw [hs₁Ω]; exact hlam2
    · intro a b he hnm hnd ha hb
      rw [hVout] at ha hb
      rw [hE₁] at he
      rw [hs₁M] at hnm
      rw [hs₁Ω, hn] at hnd
      exact hmaxS a b he hnm hnd (by exact_mod_cast ha) (by exact_mod_cast hb)
  · -- equation
    rw [hVout, hVin]
    have hδ2 : P.δ i / 2 = (hI : ℝ) * u := by rw [hd, hdh]; push_cast; ring
    have hΩ2 : (shrinkSt s₁ Ω' EB' i).Ω = T.Ω ∪ Ω' := by rw [shrinkSt, hs₁Ω]
    have hz2 : ∀ B, (shrinkSt s₁ Ω' EB' i).z B = ((if B ∈ Ω' then 0 else T.z B : ℤ) : ℝ) * u := by
      intro B
      by_cases hB : B ∈ Ω' <;> simp [shrinkSt, hs₁, augSt, hmz, hB]
    have hz : ∀ B (c1 c2 : Prop) {_ : Decidable c1} {_ : Decidable c2},
        (c1 ↔ IsRoot (T.Ω ∪ Ω') B ∧ B ⊆ Sout) → (c2 ↔ IsRoot (T.Ω ∪ Ω') B ∧ B ⊆ Sin) →
        (if c1 then (shrinkSt s₁ Ω' EB' i).z B + P.δ i
         else if c2 then (shrinkSt s₁ Ω' EB' i).z B - P.δ i
         else (shrinkSt s₁ Ω' EB' i).z B) = (zAfter T.Ω T.z Ω' Sout Sin dI B : ℝ) * u := by
      intro B c1 c2 _ _ h1 h2
      rw [hz2 B, hd]
      unfold zAfter
      by_cases a1 : IsRoot (T.Ω ∪ Ω') B ∧ B ⊆ Sout
      · rw [if_pos (h1.2 a1), if_pos a1]; (try split_ifs) <;> push_cast <;> (try ring)
      · rw [if_neg (mt h1.1 a1), if_neg a1]
        by_cases a2 : IsRoot (T.Ω ∪ Ω') B ∧ B ⊆ Sin
        · rw [if_pos (h2.2 a2), if_pos a2]; (try split_ifs) <;> push_cast <;> (try ring)
        · rw [if_neg (mt h2.1 a2), if_neg a2]
    unfold nextSt dissolve dualAdjust
    simp only [State.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
    · rw [hTM, shrinkSt, hs₁M]
    · rw [hTΩ]
      ext B
      simp only [Finset.mem_filter]
      rw [hΩ2]
      apply and_congr Iff.rfl
      apply exists_congr; intro B'
      apply and_congr Iff.rfl; apply and_congr Iff.rfl
      rw [hz B' _ _ ?_ ?_]
      · rw [ne_eq, ne_eq, mul_eq_zero, not_or, Int.cast_eq_zero]
        exact ⟨fun h => ⟨h, hu.ne'⟩, fun h => h.1⟩
      · simp only [Finset.coe_subset]
      · simp only [Finset.coe_subset]
    · funext B; rw [hTEB]; rfl
    · funext v
      have hy1 : (shrinkSt s₁ Ω' EB' i).y v = (T.y v : ℝ) * u := by
        simp only [shrinkSt, hs₁, augSt, hmy]
      rw [hTy v, hy1, hδ2]
      simp only [Finset.mem_coe]
      (try split_ifs) <;> push_cast <;> (try ring)
    · funext B
      rw [hTz B, hz B _ _ ?_ ?_]
      · simp only [hΩ2, Finset.coe_subset]
      · simp only [hΩ2, Finset.coe_subset]
    · have hyf : (shrinkSt s₁ Ω' EB' i).yfree = (T.yfree : ℝ) * u := by
        simp only [shrinkSt, hs₁, augSt, hmyf]
      rw [hTyf, hyf, hδ2]; push_cast; ring

end ApproxMWM.Scaling.CE

namespace ApproxMWM.Scaling.CE
open Finset

universe u

abbrev VV : Type u := ULift.{u} (Fin 6)

def vx (k : Fin 6) : VV.{u} := ⟨k⟩

def lk {α β : Type*} [DecidableEq α] : List (α × β) → β → α → β
  | [], d, _ => d
  | (k, v) :: t, d, a => if a = k then v else lk t d a

def vsL : List VV.{u} := [vx 0, vx 1, vx 2, vx 3, vx 4, vx 5]

theorem vsL_complete : ∀ v : VV.{u}, v ∈ vsL.{u} := by
  intro v; cases v with | up k => fin_cases k <;> simp [vsL, vx]

/-- edge weights (symmetric); 0 = no edge -/
def wt (a b : Fin 6) : ℕ :=
  let W : List (List ℕ) :=
    [[0, 8, 8, 4, 0, 0],
     [8, 0, 8, 0, 2, 0],
     [8, 8, 0, 0, 0, 1],
     [4, 0, 0, 0, 4, 0],
     [0, 2, 0, 4, 0, 0],
     [0, 0, 1, 0, 0, 0]]
  (W.getD a []).getD b 0

theorem wt_symm : ∀ a b : Fin 6, wt a b = wt b a := by decide

def Gc : SimpleGraph VV.{u} where
  Adj a b := 0 < wt a.down b.down
  symm := ⟨fun (a b : VV.{u}) (h : 0 < wt a.down b.down) => show 0 < wt b.down a.down by rwa [wt_symm]⟩
  loopless := ⟨fun (a : VV.{u}) (h : 0 < wt a.down a.down) => by
    revert h; generalize a.down = x; revert x; decide⟩

instance : DecidableRel (Gc.{u}).Adj := fun a b => inferInstanceAs (Decidable (0 < wt a.down b.down))

def wc : Sym2 VV.{u} → ℕ := Sym2.lift ⟨fun a b => wt a.down b.down, fun _ _ => wt_symm _ _⟩

def wIc (e : Sym2 VV.{u}) : ℤ := 32 * (wc e : ℤ)

def Pc : Params := ⟨3, 4, by norm_num⟩

end ApproxMWM.Scaling.CE

namespace ApproxMWM.Scaling.CE
open Finset
universe u

noncomputable def uu : ℝ := 1 / 32

theorem uu_pos : 0 < uu := by unfold uu; norm_num

theorem Pc_delta (i : ℕ) : Pc.δ i = 1 / 2 ^ (i + 1) := by
  unfold Params.δ Params.eps' Params.N Pc; field_simp; ring

theorem Pc_d0 : Pc.δ 0 = ((16 : ℤ) : ℝ) * uu := by rw [Pc_delta]; unfold uu; norm_num
theorem Pc_d1 : Pc.δ 1 = ((8 : ℤ) : ℝ) * uu := by rw [Pc_delta]; unfold uu; norm_num
theorem Pc_d2 : Pc.δ 2 = ((4 : ℤ) : ℝ) * uu := by rw [Pc_delta]; unfold uu; norm_num
theorem Pc_d3 : Pc.δ 3 = ((2 : ℤ) : ℝ) * uu := by rw [Pc_delta]; unfold uu; norm_num

theorem Pc_w (i : ℕ) (e : Sym2 VV.{u}) : truncW Pc wc i e = (wIc e : ℝ) * uu := by
  unfold truncW
  rw [Pc_delta]
  have : (wc e : ℝ) / (1 / 2 ^ (i + 1)) = ((wc e * 2 ^ (i + 1) : ℕ) : ℝ) := by
    push_cast; field_simp
  rw [this, Int.floor_natCast]
  unfold wIc uu; push_cast; field_simp

theorem Pc_sc (i : ℕ) (hi : i ≤ 3) (e : Sym2 VV.{u}) : i ≤ scaleOf Pc wc e + Pc.g := by
  show i ≤ scaleOf Pc wc e + 4; omega

theorem Pc_t0 : Pc.target 0 = ((56 : ℤ) : ℝ) * uu := by
  unfold Params.target; rw [if_pos (by decide)]; rw [Pc_delta]; unfold Params.N Pc uu; norm_num
theorem Pc_t1 : Pc.target 1 = ((28 : ℤ) : ℝ) * uu := by
  unfold Params.target; rw [if_pos (by decide)]; rw [Pc_delta]; unfold Params.N Pc uu; norm_num
theorem Pc_t2 : Pc.target 2 = ((14 : ℤ) : ℝ) * uu := by
  unfold Params.target; rw [if_pos (by decide)]; rw [Pc_delta]; unfold Params.N Pc uu; norm_num
theorem Pc_t3 : Pc.target 3 = ((0 : ℤ) : ℝ) * uu := by
  unfold Params.target; rw [if_neg (by decide)]; simp

def tabPrep {V : Type*} (T : Tab V) (d : ℤ) : Tab V :=
  { M := T.M, Ω := T.Ω, EB := T.EB, y := fun v => T.y v + d, z := T.z, yfree := T.yfree + d }

theorem matches_prep {V : Type*} [Fintype V] [DecidableEq V] {P : Params} {i : ℕ} {u : ℝ}
    {s : State V} {T : Tab V} (hm : Matches u s T) {d : ℤ} (hd : P.δ (i + 1) = (d : ℝ) * u) :
    Matches u (prepare P i s) (tabPrep T d) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hm
  refine ⟨h1, h2, h3, ?_, h5, ?_⟩
  · simp only [prepare, tabPrep, h4, hd]; funext v; push_cast; ring
  · simp only [prepare, tabPrep, h6, hd]; push_cast; ring

theorem sr_step {V : Type*} [Fintype V] [DecidableEq V] {P : Params} {G : SimpleGraph V}
    {el : EligRule V} {i : ℕ} {u : ℝ} (hu : 0 < u) {s s₁ s' : State V} {T : Tab V}
    (hm : Matches u s T) {tI : ℤ} (ht : P.target i = (tI : ℝ) * u) (hlt : tI < T.yfree)
    (hit : Iter P G el i s s₁) (hr : ScaleRun P G el i s₁ s') : ScaleRun P G el i s s' := by
  refine ScaleRun.step s s₁ s' ?_ hit hr
  rw [hm.2.2.2.2.2, ht]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hlt) hu

theorem sr_stop {V : Type*} [Fintype V] [DecidableEq V] {P : Params} {G : SimpleGraph V}
    {el : EligRule V} {i : ℕ} {u : ℝ} (hu : 0 < u) {s : State V} {T : Tab V}
    (hm : Matches u s T) {tI : ℤ} (ht : P.target i = (tI : ℝ) * u) (hle : T.yfree ≤ tI) :
    ScaleRun P G el i s s := by
  refine ScaleRun.stop s ?_
  rw [hm.2.2.2.2.2, ht]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hu.le

end ApproxMWM.Scaling.CE

namespace ApproxMWM.Scaling.CE
open Finset
universe u

def T0 : Tab VV := { M := ∅, Ω := ∅, EB := lk [] ∅, y := lk [(vx 0, 120), (vx 1, 120), (vx 2, 120), (vx 3, 120), (vx 4, 120), (vx 5, 120)] 0, z := lk [] 0, yfree := 120 }
def T1 : Tab VV := { M := {s(vx 0, vx 2)}, Ω := ∅, EB := lk [] ∅, y := lk [(vx 0, 128), (vx 1, 112), (vx 2, 128), (vx 3, 112), (vx 4, 112), (vx 5, 112)] 0, z := lk [] 0, yfree := 112 }
def Psi1 : List (VV × List (VV × VV) × List VV) := [(vx 0, [(vx 0, vx 2)], [vx 0, vx 2])]
def Om1 : Finset (Finset VV) := ∅
def bw1 : List (BW VV) := []
def So1 : Finset VV := {vx 1, vx 3, vx 4, vx 5}
def Si1 : Finset VV := {vx 0, vx 2}
def NT1 : VV → Finset VV := lk [(vx 0, {vx 0}), (vx 1, {vx 1}), (vx 2, {vx 2}), (vx 3, {vx 3}), (vx 4, {vx 4}), (vx 5, {vx 5})] ∅
def EL0_1 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)]
def EL1_1 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 1, vx 2)]
def A0_1 : List (VV × List (VV × VV)) := [(vx 0, []), (vx 0, [(vx 0, vx 1)]), (vx 0, [(vx 0, vx 2)]), (vx 1, []), (vx 1, [(vx 1, vx 0)]), (vx 1, [(vx 1, vx 2)]), (vx 2, []), (vx 2, [(vx 2, vx 0)]), (vx 2, [(vx 2, vx 1)]), (vx 3, []), (vx 4, []), (vx 5, [])]
def A1_1 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 1, [(vx 1, vx 0)]), (vx 1, [(vx 1, vx 2)]), (vx 3, []), (vx 4, []), (vx 5, [])]
def T2 : Tab VV := { M := {s(vx 0, vx 2)}, Ω := {{vx 0, vx 1, vx 2}}, EB := lk [({vx 0, vx 1, vx 2}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)})] ∅, y := lk [(vx 0, 120), (vx 1, 104), (vx 2, 120), (vx 3, 104), (vx 4, 104), (vx 5, 104)] 0, z := lk [({vx 0, vx 1, vx 2}, 16)] 0, yfree := 104 }
def Psi2 : List (VV × List (VV × VV) × List VV) := []
def Om2 : Finset (Finset VV) := {{vx 0, vx 1, vx 2}}
def bw2 : List (BW VV) := [⟨{vx 0, vx 1, vx 2}, [{vx 1}, {vx 2}, {vx 0}], [vx 1, vx 2, vx 0], [vx 2, vx 0, vx 1], vx 0⟩]
def So2 : Finset VV := {vx 0, vx 1, vx 2, vx 3, vx 4, vx 5}
def Si2 : Finset VV := ∅
def NT2 : VV → Finset VV := lk [(vx 0, {vx 0}), (vx 1, {vx 1}), (vx 2, {vx 2}), (vx 3, {vx 3}), (vx 4, {vx 4}), (vx 5, {vx 5})] ∅
def EL0_2 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)]
def EL1_2 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)]
def A0_2 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 1, [(vx 1, vx 0)]), (vx 1, [(vx 1, vx 0), (vx 0, vx 2)]), (vx 1, [(vx 1, vx 2)]), (vx 1, [(vx 1, vx 2), (vx 2, vx 0)]), (vx 3, []), (vx 4, []), (vx 5, [])]
def A1_2 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 1, [(vx 1, vx 0)]), (vx 1, [(vx 1, vx 0), (vx 0, vx 2)]), (vx 1, [(vx 1, vx 2)]), (vx 1, [(vx 1, vx 2), (vx 2, vx 0)]), (vx 3, []), (vx 4, []), (vx 5, [])]
def T3 : Tab VV := { M := {s(vx 0, vx 2)}, Ω := {{vx 0, vx 1, vx 2}}, EB := lk [({vx 0, vx 1, vx 2}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)})] ∅, y := lk [(vx 0, 112), (vx 1, 96), (vx 2, 112), (vx 3, 96), (vx 4, 96), (vx 5, 96)] 0, z := lk [({vx 0, vx 1, vx 2}, 32)] 0, yfree := 96 }
def Psi3 : List (VV × List (VV × VV) × List VV) := []
def Om3 : Finset (Finset VV) := ∅
def bw3 : List (BW VV) := []
def So3 : Finset VV := {vx 0, vx 1, vx 2, vx 3, vx 4, vx 5}
def Si3 : Finset VV := ∅
def NT3 : VV → Finset VV := lk [(vx 0, {vx 0, vx 1, vx 2}), (vx 1, {vx 0, vx 1, vx 2}), (vx 2, {vx 0, vx 1, vx 2}), (vx 3, {vx 3}), (vx 4, {vx 4}), (vx 5, {vx 5})] ∅
def EL0_3 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)]
def EL1_3 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)]
def A0_3 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 3, []), (vx 4, []), (vx 5, [])]
def A1_3 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 3, []), (vx 4, []), (vx 5, [])]
def T4 : Tab VV := { M := {s(vx 0, vx 2)}, Ω := {{vx 0, vx 1, vx 2}}, EB := lk [({vx 0, vx 1, vx 2}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)})] ∅, y := lk [(vx 0, 104), (vx 1, 88), (vx 2, 104), (vx 3, 88), (vx 4, 88), (vx 5, 88)] 0, z := lk [({vx 0, vx 1, vx 2}, 48)] 0, yfree := 88 }
def Psi4 : List (VV × List (VV × VV) × List VV) := []
def Om4 : Finset (Finset VV) := ∅
def bw4 : List (BW VV) := []
def So4 : Finset VV := {vx 0, vx 1, vx 2, vx 3, vx 4, vx 5}
def Si4 : Finset VV := ∅
def NT4 : VV → Finset VV := lk [(vx 0, {vx 0, vx 1, vx 2}), (vx 1, {vx 0, vx 1, vx 2}), (vx 2, {vx 0, vx 1, vx 2}), (vx 3, {vx 3}), (vx 4, {vx 4}), (vx 5, {vx 5})] ∅
def EL0_4 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)]
def EL1_4 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)]
def A0_4 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 3, []), (vx 4, []), (vx 5, [])]
def A1_4 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 3, []), (vx 4, []), (vx 5, [])]
def T5 : Tab VV := { M := {s(vx 0, vx 2)}, Ω := {{vx 0, vx 1, vx 2}}, EB := lk [({vx 0, vx 1, vx 2}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)})] ∅, y := lk [(vx 0, 96), (vx 1, 80), (vx 2, 96), (vx 3, 80), (vx 4, 80), (vx 5, 80)] 0, z := lk [({vx 0, vx 1, vx 2}, 64)] 0, yfree := 80 }
def Psi5 : List (VV × List (VV × VV) × List VV) := []
def Om5 : Finset (Finset VV) := ∅
def bw5 : List (BW VV) := []
def So5 : Finset VV := {vx 0, vx 1, vx 2, vx 3, vx 4, vx 5}
def Si5 : Finset VV := ∅
def NT5 : VV → Finset VV := lk [(vx 0, {vx 0, vx 1, vx 2}), (vx 1, {vx 0, vx 1, vx 2}), (vx 2, {vx 0, vx 1, vx 2}), (vx 3, {vx 3}), (vx 4, {vx 4}), (vx 5, {vx 5})] ∅
def EL0_5 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)]
def EL1_5 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)]
def A0_5 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 3, []), (vx 4, []), (vx 5, [])]
def A1_5 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 3, []), (vx 4, []), (vx 5, [])]
def T6 : Tab VV := { M := {s(vx 0, vx 2)}, Ω := {{vx 0, vx 1, vx 2}}, EB := lk [({vx 0, vx 1, vx 2}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)})] ∅, y := lk [(vx 0, 88), (vx 1, 72), (vx 2, 88), (vx 3, 72), (vx 4, 72), (vx 5, 72)] 0, z := lk [({vx 0, vx 1, vx 2}, 80)] 0, yfree := 72 }
def Psi6 : List (VV × List (VV × VV) × List VV) := []
def Om6 : Finset (Finset VV) := ∅
def bw6 : List (BW VV) := []
def So6 : Finset VV := {vx 0, vx 1, vx 2, vx 3, vx 4, vx 5}
def Si6 : Finset VV := ∅
def NT6 : VV → Finset VV := lk [(vx 0, {vx 0, vx 1, vx 2}), (vx 1, {vx 0, vx 1, vx 2}), (vx 2, {vx 0, vx 1, vx 2}), (vx 3, {vx 3}), (vx 4, {vx 4}), (vx 5, {vx 5})] ∅
def EL0_6 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)]
def EL1_6 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)]
def A0_6 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 3, []), (vx 4, []), (vx 5, [])]
def A1_6 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 3, []), (vx 4, []), (vx 5, [])]
def T7 : Tab VV := { M := {s(vx 0, vx 2)}, Ω := {{vx 0, vx 1, vx 2}}, EB := lk [({vx 0, vx 1, vx 2}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)})] ∅, y := lk [(vx 0, 80), (vx 1, 64), (vx 2, 80), (vx 3, 64), (vx 4, 64), (vx 5, 64)] 0, z := lk [({vx 0, vx 1, vx 2}, 96)] 0, yfree := 64 }
def Psi7 : List (VV × List (VV × VV) × List VV) := []
def Om7 : Finset (Finset VV) := ∅
def bw7 : List (BW VV) := []
def So7 : Finset VV := {vx 0, vx 1, vx 2, vx 3, vx 4, vx 5}
def Si7 : Finset VV := ∅
def NT7 : VV → Finset VV := lk [(vx 0, {vx 0, vx 1, vx 2}), (vx 1, {vx 0, vx 1, vx 2}), (vx 2, {vx 0, vx 1, vx 2}), (vx 3, {vx 3}), (vx 4, {vx 4}), (vx 5, {vx 5})] ∅
def EL0_7 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)]
def EL1_7 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)]
def A0_7 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 3, []), (vx 4, []), (vx 5, [])]
def A1_7 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 3, []), (vx 4, []), (vx 5, [])]
def T8 : Tab VV := { M := {s(vx 0, vx 2)}, Ω := {{vx 0, vx 1, vx 2}}, EB := lk [({vx 0, vx 1, vx 2}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)})] ∅, y := lk [(vx 0, 72), (vx 1, 56), (vx 2, 72), (vx 3, 56), (vx 4, 56), (vx 5, 56)] 0, z := lk [({vx 0, vx 1, vx 2}, 112)] 0, yfree := 56 }
def Psi8 : List (VV × List (VV × VV) × List VV) := []
def Om8 : Finset (Finset VV) := ∅
def bw8 : List (BW VV) := []
def So8 : Finset VV := {vx 0, vx 1, vx 2, vx 3, vx 4, vx 5}
def Si8 : Finset VV := ∅
def NT8 : VV → Finset VV := lk [(vx 0, {vx 0, vx 1, vx 2}), (vx 1, {vx 0, vx 1, vx 2}), (vx 2, {vx 0, vx 1, vx 2}), (vx 3, {vx 3}), (vx 4, {vx 4}), (vx 5, {vx 5})] ∅
def EL0_8 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)]
def EL1_8 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)]
def A0_8 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 3, []), (vx 4, []), (vx 5, [])]
def A1_8 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 3, []), (vx 4, []), (vx 5, [])]
def T9 : Tab VV := { M := {s(vx 0, vx 2)}, Ω := {{vx 0, vx 1, vx 2}}, EB := lk [({vx 0, vx 1, vx 2}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)})] ∅, y := lk [(vx 0, 76), (vx 1, 60), (vx 2, 76), (vx 3, 60), (vx 4, 60), (vx 5, 60)] 0, z := lk [({vx 0, vx 1, vx 2}, 120)] 0, yfree := 60 }
def Psi9 : List (VV × List (VV × VV) × List VV) := []
def Om9 : Finset (Finset VV) := ∅
def bw9 : List (BW VV) := []
def So9 : Finset VV := {vx 0, vx 1, vx 2, vx 3, vx 4, vx 5}
def Si9 : Finset VV := ∅
def NT9 : VV → Finset VV := lk [(vx 0, {vx 0, vx 1, vx 2}), (vx 1, {vx 0, vx 1, vx 2}), (vx 2, {vx 0, vx 1, vx 2}), (vx 3, {vx 3}), (vx 4, {vx 4}), (vx 5, {vx 5})] ∅
def EL0_9 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)]
def EL1_9 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)]
def A0_9 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 3, []), (vx 4, []), (vx 5, [])]
def A1_9 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 3, []), (vx 4, []), (vx 5, [])]
def T10 : Tab VV := { M := {s(vx 0, vx 2), s(vx 3, vx 4)}, Ω := {{vx 0, vx 1, vx 2}}, EB := lk [({vx 0, vx 1, vx 2}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)})] ∅, y := lk [(vx 0, 72), (vx 1, 56), (vx 2, 72), (vx 3, 60), (vx 4, 60), (vx 5, 56)] 0, z := lk [({vx 0, vx 1, vx 2}, 128)] 0, yfree := 56 }
def Psi10 : List (VV × List (VV × VV) × List VV) := [(vx 4, [(vx 4, vx 3)], [vx 3, vx 4])]
def Om10 : Finset (Finset VV) := ∅
def bw10 : List (BW VV) := []
def So10 : Finset VV := {vx 0, vx 1, vx 2, vx 5}
def Si10 : Finset VV := ∅
def NT10 : VV → Finset VV := lk [(vx 0, {vx 0, vx 1, vx 2}), (vx 1, {vx 0, vx 1, vx 2}), (vx 2, {vx 0, vx 1, vx 2}), (vx 3, {vx 3}), (vx 4, {vx 4}), (vx 5, {vx 5})] ∅
def EL0_10 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2), s(vx 3, vx 4)]
def EL1_10 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)]
def A0_10 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 3, []), (vx 3, [(vx 3, vx 4)]), (vx 4, []), (vx 4, [(vx 4, vx 3)]), (vx 5, [])]
def A1_10 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 5, [])]
def T11 : Tab VV := { M := {s(vx 0, vx 2), s(vx 3, vx 4)}, Ω := {{vx 0, vx 1, vx 2}}, EB := lk [({vx 0, vx 1, vx 2}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)})] ∅, y := lk [(vx 0, 68), (vx 1, 52), (vx 2, 68), (vx 3, 60), (vx 4, 60), (vx 5, 52)] 0, z := lk [({vx 0, vx 1, vx 2}, 136)] 0, yfree := 52 }
def Psi11 : List (VV × List (VV × VV) × List VV) := []
def Om11 : Finset (Finset VV) := ∅
def bw11 : List (BW VV) := []
def So11 : Finset VV := {vx 0, vx 1, vx 2, vx 5}
def Si11 : Finset VV := ∅
def NT11 : VV → Finset VV := lk [(vx 0, {vx 0, vx 1, vx 2}), (vx 1, {vx 0, vx 1, vx 2}), (vx 2, {vx 0, vx 1, vx 2}), (vx 3, {vx 3}), (vx 4, {vx 4}), (vx 5, {vx 5})] ∅
def EL0_11 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)]
def EL1_11 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)]
def A0_11 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 5, [])]
def A1_11 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 5, [])]
def T12 : Tab VV := { M := {s(vx 0, vx 2), s(vx 3, vx 4)}, Ω := {{vx 0, vx 1, vx 2}}, EB := lk [({vx 0, vx 1, vx 2}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)})] ∅, y := lk [(vx 0, 64), (vx 1, 48), (vx 2, 64), (vx 3, 60), (vx 4, 60), (vx 5, 48)] 0, z := lk [({vx 0, vx 1, vx 2}, 144)] 0, yfree := 48 }
def Psi12 : List (VV × List (VV × VV) × List VV) := []
def Om12 : Finset (Finset VV) := ∅
def bw12 : List (BW VV) := []
def So12 : Finset VV := {vx 0, vx 1, vx 2, vx 5}
def Si12 : Finset VV := ∅
def NT12 : VV → Finset VV := lk [(vx 0, {vx 0, vx 1, vx 2}), (vx 1, {vx 0, vx 1, vx 2}), (vx 2, {vx 0, vx 1, vx 2}), (vx 3, {vx 3}), (vx 4, {vx 4}), (vx 5, {vx 5})] ∅
def EL0_12 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)]
def EL1_12 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)]
def A0_12 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 5, [])]
def A1_12 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 5, [])]
def T13 : Tab VV := { M := {s(vx 0, vx 2), s(vx 3, vx 4)}, Ω := {{vx 0, vx 1, vx 2}}, EB := lk [({vx 0, vx 1, vx 2}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)})] ∅, y := lk [(vx 0, 60), (vx 1, 44), (vx 2, 60), (vx 3, 60), (vx 4, 60), (vx 5, 44)] 0, z := lk [({vx 0, vx 1, vx 2}, 152)] 0, yfree := 44 }
def Psi13 : List (VV × List (VV × VV) × List VV) := []
def Om13 : Finset (Finset VV) := ∅
def bw13 : List (BW VV) := []
def So13 : Finset VV := {vx 0, vx 1, vx 2, vx 5}
def Si13 : Finset VV := ∅
def NT13 : VV → Finset VV := lk [(vx 0, {vx 0, vx 1, vx 2}), (vx 1, {vx 0, vx 1, vx 2}), (vx 2, {vx 0, vx 1, vx 2}), (vx 3, {vx 3}), (vx 4, {vx 4}), (vx 5, {vx 5})] ∅
def EL0_13 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)]
def EL1_13 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)]
def A0_13 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 5, [])]
def A1_13 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 5, [])]
def T14 : Tab VV := { M := {s(vx 0, vx 2), s(vx 3, vx 4)}, Ω := {{vx 0, vx 1, vx 2}}, EB := lk [({vx 0, vx 1, vx 2}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)})] ∅, y := lk [(vx 0, 56), (vx 1, 40), (vx 2, 56), (vx 3, 64), (vx 4, 60), (vx 5, 40)] 0, z := lk [({vx 0, vx 1, vx 2}, 160)] 0, yfree := 40 }
def Psi14 : List (VV × List (VV × VV) × List VV) := []
def Om14 : Finset (Finset VV) := ∅
def bw14 : List (BW VV) := []
def So14 : Finset VV := {vx 0, vx 1, vx 2, vx 5}
def Si14 : Finset VV := {vx 3}
def NT14 : VV → Finset VV := lk [(vx 0, {vx 0, vx 1, vx 2}), (vx 1, {vx 0, vx 1, vx 2}), (vx 2, {vx 0, vx 1, vx 2}), (vx 3, {vx 3}), (vx 4, {vx 4}), (vx 5, {vx 5})] ∅
def EL0_14 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2)]
def EL1_14 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2)]
def A0_14 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 1, [(vx 0, vx 3)]), (vx 5, [])]
def A1_14 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 1, [(vx 0, vx 3)]), (vx 5, [])]
def T15 : Tab VV := { M := {s(vx 0, vx 2), s(vx 3, vx 4)}, Ω := {{vx 0, vx 1, vx 2}}, EB := lk [({vx 0, vx 1, vx 2}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)})] ∅, y := lk [(vx 0, 52), (vx 1, 36), (vx 2, 52), (vx 3, 68), (vx 4, 60), (vx 5, 36)] 0, z := lk [({vx 0, vx 1, vx 2}, 168)] 0, yfree := 36 }
def Psi15 : List (VV × List (VV × VV) × List VV) := []
def Om15 : Finset (Finset VV) := ∅
def bw15 : List (BW VV) := []
def So15 : Finset VV := {vx 0, vx 1, vx 2, vx 5}
def Si15 : Finset VV := {vx 3}
def NT15 : VV → Finset VV := lk [(vx 0, {vx 0, vx 1, vx 2}), (vx 1, {vx 0, vx 1, vx 2}), (vx 2, {vx 0, vx 1, vx 2}), (vx 3, {vx 3}), (vx 4, {vx 4}), (vx 5, {vx 5})] ∅
def EL0_15 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2)]
def EL1_15 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2)]
def A0_15 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 1, [(vx 0, vx 3)]), (vx 5, [])]
def A1_15 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 1, [(vx 0, vx 3)]), (vx 5, [])]
def T16 : Tab VV := { M := {s(vx 0, vx 2), s(vx 3, vx 4)}, Ω := {{vx 0, vx 1, vx 2}}, EB := lk [({vx 0, vx 1, vx 2}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)})] ∅, y := lk [(vx 0, 48), (vx 1, 32), (vx 2, 48), (vx 3, 72), (vx 4, 56), (vx 5, 32)] 0, z := lk [({vx 0, vx 1, vx 2}, 176)] 0, yfree := 32 }
def Psi16 : List (VV × List (VV × VV) × List VV) := []
def Om16 : Finset (Finset VV) := ∅
def bw16 : List (BW VV) := []
def So16 : Finset VV := {vx 0, vx 1, vx 2, vx 4, vx 5}
def Si16 : Finset VV := {vx 3}
def NT16 : VV → Finset VV := lk [(vx 0, {vx 0, vx 1, vx 2}), (vx 1, {vx 0, vx 1, vx 2}), (vx 2, {vx 0, vx 1, vx 2}), (vx 3, {vx 3}), (vx 4, {vx 4}), (vx 5, {vx 5})] ∅
def EL0_16 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 3, vx 4)]
def EL1_16 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 3, vx 4)]
def A0_16 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 1, [(vx 0, vx 3)]), (vx 1, [(vx 0, vx 3), (vx 3, vx 4)]), (vx 5, [])]
def A1_16 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 1, [(vx 0, vx 3)]), (vx 1, [(vx 0, vx 3), (vx 3, vx 4)]), (vx 5, [])]
def T17 : Tab VV := { M := {s(vx 0, vx 2), s(vx 3, vx 4)}, Ω := {{vx 0, vx 1, vx 2}}, EB := lk [({vx 0, vx 1, vx 2}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)})] ∅, y := lk [(vx 0, 44), (vx 1, 28), (vx 2, 44), (vx 3, 76), (vx 4, 52), (vx 5, 28)] 0, z := lk [({vx 0, vx 1, vx 2}, 184)] 0, yfree := 28 }
def Psi17 : List (VV × List (VV × VV) × List VV) := []
def Om17 : Finset (Finset VV) := ∅
def bw17 : List (BW VV) := []
def So17 : Finset VV := {vx 0, vx 1, vx 2, vx 4, vx 5}
def Si17 : Finset VV := {vx 3}
def NT17 : VV → Finset VV := lk [(vx 0, {vx 0, vx 1, vx 2}), (vx 1, {vx 0, vx 1, vx 2}), (vx 2, {vx 0, vx 1, vx 2}), (vx 3, {vx 3}), (vx 4, {vx 4}), (vx 5, {vx 5})] ∅
def EL0_17 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 3, vx 4)]
def EL1_17 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 3, vx 4)]
def A0_17 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 1, [(vx 0, vx 3)]), (vx 1, [(vx 0, vx 3), (vx 3, vx 4)]), (vx 5, [])]
def A1_17 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 1, [(vx 0, vx 3)]), (vx 1, [(vx 0, vx 3), (vx 3, vx 4)]), (vx 5, [])]
def T18 : Tab VV := { M := {s(vx 0, vx 2), s(vx 3, vx 4)}, Ω := {{vx 0, vx 1, vx 2}}, EB := lk [({vx 0, vx 1, vx 2}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)})] ∅, y := lk [(vx 0, 46), (vx 1, 30), (vx 2, 46), (vx 3, 80), (vx 4, 56), (vx 5, 30)] 0, z := lk [({vx 0, vx 1, vx 2}, 188)] 0, yfree := 30 }
def Psi18 : List (VV × List (VV × VV) × List VV) := []
def Om18 : Finset (Finset VV) := ∅
def bw18 : List (BW VV) := []
def So18 : Finset VV := {vx 0, vx 1, vx 2, vx 5}
def Si18 : Finset VV := ∅
def NT18 : VV → Finset VV := lk [(vx 0, {vx 0, vx 1, vx 2}), (vx 1, {vx 0, vx 1, vx 2}), (vx 2, {vx 0, vx 1, vx 2}), (vx 3, {vx 3}), (vx 4, {vx 4}), (vx 5, {vx 5})] ∅
def EL0_18 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2), s(vx 3, vx 4)]
def EL1_18 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2), s(vx 3, vx 4)]
def A0_18 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 5, [])]
def A1_18 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 5, [])]
def T19 : Tab VV := { M := {s(vx 0, vx 2), s(vx 3, vx 4)}, Ω := {{vx 0, vx 1, vx 2}}, EB := lk [({vx 0, vx 1, vx 2}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)})] ∅, y := lk [(vx 0, 44), (vx 1, 28), (vx 2, 44), (vx 3, 80), (vx 4, 56), (vx 5, 28)] 0, z := lk [({vx 0, vx 1, vx 2}, 192)] 0, yfree := 28 }
def Psi19 : List (VV × List (VV × VV) × List VV) := []
def Om19 : Finset (Finset VV) := ∅
def bw19 : List (BW VV) := []
def So19 : Finset VV := {vx 0, vx 1, vx 2, vx 5}
def Si19 : Finset VV := ∅
def NT19 : VV → Finset VV := lk [(vx 0, {vx 0, vx 1, vx 2}), (vx 1, {vx 0, vx 1, vx 2}), (vx 2, {vx 0, vx 1, vx 2}), (vx 3, {vx 3}), (vx 4, {vx 4}), (vx 5, {vx 5})] ∅
def EL0_19 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2), s(vx 3, vx 4)]
def EL1_19 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2), s(vx 3, vx 4)]
def A0_19 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 5, [])]
def A1_19 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 5, [])]
def T20 : Tab VV := { M := {s(vx 0, vx 2), s(vx 3, vx 4)}, Ω := {{vx 0, vx 1, vx 2}}, EB := lk [({vx 0, vx 1, vx 2}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)})] ∅, y := lk [(vx 0, 42), (vx 1, 26), (vx 2, 42), (vx 3, 82), (vx 4, 54), (vx 5, 26)] 0, z := lk [({vx 0, vx 1, vx 2}, 196)] 0, yfree := 26 }
def Psi20 : List (VV × List (VV × VV) × List VV) := []
def Om20 : Finset (Finset VV) := ∅
def bw20 : List (BW VV) := []
def So20 : Finset VV := {vx 0, vx 1, vx 2, vx 4, vx 5}
def Si20 : Finset VV := {vx 3}
def NT20 : VV → Finset VV := lk [(vx 0, {vx 0, vx 1, vx 2}), (vx 1, {vx 0, vx 1, vx 2}), (vx 2, {vx 0, vx 1, vx 2}), (vx 3, {vx 3}), (vx 4, {vx 4}), (vx 5, {vx 5})] ∅
def EL0_20 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 3, vx 4)]
def EL1_20 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 3, vx 4)]
def A0_20 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 1, [(vx 0, vx 3)]), (vx 1, [(vx 0, vx 3), (vx 3, vx 4)]), (vx 5, [])]
def A1_20 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 1, [(vx 0, vx 3)]), (vx 1, [(vx 0, vx 3), (vx 3, vx 4)]), (vx 5, [])]
def T21 : Tab VV := { M := {s(vx 0, vx 2), s(vx 3, vx 4)}, Ω := {{vx 0, vx 1, vx 2}}, EB := lk [({vx 0, vx 1, vx 2}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)})] ∅, y := lk [(vx 0, 40), (vx 1, 24), (vx 2, 40), (vx 3, 84), (vx 4, 52), (vx 5, 24)] 0, z := lk [({vx 0, vx 1, vx 2}, 200)] 0, yfree := 24 }
def Psi21 : List (VV × List (VV × VV) × List VV) := []
def Om21 : Finset (Finset VV) := ∅
def bw21 : List (BW VV) := []
def So21 : Finset VV := {vx 0, vx 1, vx 2, vx 4, vx 5}
def Si21 : Finset VV := {vx 3}
def NT21 : VV → Finset VV := lk [(vx 0, {vx 0, vx 1, vx 2}), (vx 1, {vx 0, vx 1, vx 2}), (vx 2, {vx 0, vx 1, vx 2}), (vx 3, {vx 3}), (vx 4, {vx 4}), (vx 5, {vx 5})] ∅
def EL0_21 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 3, vx 4)]
def EL1_21 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 3, vx 4)]
def A0_21 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 1, [(vx 0, vx 3)]), (vx 1, [(vx 0, vx 3), (vx 3, vx 4)]), (vx 5, [])]
def A1_21 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 1, [(vx 0, vx 3)]), (vx 1, [(vx 0, vx 3), (vx 3, vx 4)]), (vx 5, [])]
def T22 : Tab VV := { M := {s(vx 0, vx 2), s(vx 3, vx 4)}, Ω := {{vx 0, vx 1, vx 2}}, EB := lk [({vx 0, vx 1, vx 2}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)})] ∅, y := lk [(vx 0, 38), (vx 1, 22), (vx 2, 38), (vx 3, 86), (vx 4, 50), (vx 5, 22)] 0, z := lk [({vx 0, vx 1, vx 2}, 204)] 0, yfree := 22 }
def Psi22 : List (VV × List (VV × VV) × List VV) := []
def Om22 : Finset (Finset VV) := ∅
def bw22 : List (BW VV) := []
def So22 : Finset VV := {vx 0, vx 1, vx 2, vx 4, vx 5}
def Si22 : Finset VV := {vx 3}
def NT22 : VV → Finset VV := lk [(vx 0, {vx 0, vx 1, vx 2}), (vx 1, {vx 0, vx 1, vx 2}), (vx 2, {vx 0, vx 1, vx 2}), (vx 3, {vx 3}), (vx 4, {vx 4}), (vx 5, {vx 5})] ∅
def EL0_22 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 3, vx 4)]
def EL1_22 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 3, vx 4)]
def A0_22 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 1, [(vx 0, vx 3)]), (vx 1, [(vx 0, vx 3), (vx 3, vx 4)]), (vx 5, [])]
def A1_22 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 1, [(vx 0, vx 3)]), (vx 1, [(vx 0, vx 3), (vx 3, vx 4)]), (vx 5, [])]
def T23 : Tab VV := { M := {s(vx 0, vx 2), s(vx 3, vx 4)}, Ω := {{vx 0, vx 1, vx 2}}, EB := lk [({vx 0, vx 1, vx 2}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)})] ∅, y := lk [(vx 0, 36), (vx 1, 20), (vx 2, 36), (vx 3, 88), (vx 4, 48), (vx 5, 20)] 0, z := lk [({vx 0, vx 1, vx 2}, 208)] 0, yfree := 20 }
def Psi23 : List (VV × List (VV × VV) × List VV) := []
def Om23 : Finset (Finset VV) := ∅
def bw23 : List (BW VV) := []
def So23 : Finset VV := {vx 0, vx 1, vx 2, vx 4, vx 5}
def Si23 : Finset VV := {vx 3}
def NT23 : VV → Finset VV := lk [(vx 0, {vx 0, vx 1, vx 2}), (vx 1, {vx 0, vx 1, vx 2}), (vx 2, {vx 0, vx 1, vx 2}), (vx 3, {vx 3}), (vx 4, {vx 4}), (vx 5, {vx 5})] ∅
def EL0_23 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 3, vx 4)]
def EL1_23 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 3, vx 4)]
def A0_23 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 1, [(vx 0, vx 3)]), (vx 1, [(vx 0, vx 3), (vx 3, vx 4)]), (vx 5, [])]
def A1_23 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 1, [(vx 0, vx 3)]), (vx 1, [(vx 0, vx 3), (vx 3, vx 4)]), (vx 5, [])]
def T24 : Tab VV := { M := {s(vx 0, vx 2), s(vx 3, vx 4)}, Ω := {{vx 0, vx 1, vx 2}}, EB := lk [({vx 0, vx 1, vx 2}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)})] ∅, y := lk [(vx 0, 34), (vx 1, 18), (vx 2, 34), (vx 3, 90), (vx 4, 46), (vx 5, 18)] 0, z := lk [({vx 0, vx 1, vx 2}, 212)] 0, yfree := 18 }
def Psi24 : List (VV × List (VV × VV) × List VV) := []
def Om24 : Finset (Finset VV) := ∅
def bw24 : List (BW VV) := []
def So24 : Finset VV := {vx 0, vx 1, vx 2, vx 4, vx 5}
def Si24 : Finset VV := {vx 3}
def NT24 : VV → Finset VV := lk [(vx 0, {vx 0, vx 1, vx 2}), (vx 1, {vx 0, vx 1, vx 2}), (vx 2, {vx 0, vx 1, vx 2}), (vx 3, {vx 3}), (vx 4, {vx 4}), (vx 5, {vx 5})] ∅
def EL0_24 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 3, vx 4)]
def EL1_24 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 3, vx 4)]
def A0_24 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 1, [(vx 0, vx 3)]), (vx 1, [(vx 0, vx 3), (vx 3, vx 4)]), (vx 5, [])]
def A1_24 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 1, [(vx 0, vx 3)]), (vx 1, [(vx 0, vx 3), (vx 3, vx 4)]), (vx 5, [])]
def T25 : Tab VV := { M := {s(vx 0, vx 2), s(vx 3, vx 4)}, Ω := {{vx 0, vx 1, vx 2}}, EB := lk [({vx 0, vx 1, vx 2}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)})] ∅, y := lk [(vx 0, 32), (vx 1, 16), (vx 2, 32), (vx 3, 92), (vx 4, 44), (vx 5, 16)] 0, z := lk [({vx 0, vx 1, vx 2}, 216)] 0, yfree := 16 }
def Psi25 : List (VV × List (VV × VV) × List VV) := []
def Om25 : Finset (Finset VV) := ∅
def bw25 : List (BW VV) := []
def So25 : Finset VV := {vx 0, vx 1, vx 2, vx 4, vx 5}
def Si25 : Finset VV := {vx 3}
def NT25 : VV → Finset VV := lk [(vx 0, {vx 0, vx 1, vx 2}), (vx 1, {vx 0, vx 1, vx 2}), (vx 2, {vx 0, vx 1, vx 2}), (vx 3, {vx 3}), (vx 4, {vx 4}), (vx 5, {vx 5})] ∅
def EL0_25 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 3, vx 4)]
def EL1_25 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 3, vx 4)]
def A0_25 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 1, [(vx 0, vx 3)]), (vx 1, [(vx 0, vx 3), (vx 3, vx 4)]), (vx 5, [])]
def A1_25 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 1, [(vx 0, vx 3)]), (vx 1, [(vx 0, vx 3), (vx 3, vx 4)]), (vx 5, [])]
def T26 : Tab VV := { M := {s(vx 0, vx 2), s(vx 3, vx 4)}, Ω := {{vx 0, vx 1, vx 2}, {vx 0, vx 1, vx 2, vx 3, vx 4}}, EB := lk [({vx 0, vx 1, vx 2}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)}), ({vx 0, vx 1, vx 2, vx 3, vx 4}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)})] ∅, y := lk [(vx 0, 30), (vx 1, 14), (vx 2, 30), (vx 3, 90), (vx 4, 42), (vx 5, 14)] 0, z := lk [({vx 0, vx 1, vx 2}, 216), ({vx 0, vx 1, vx 2, vx 3, vx 4}, 4)] 0, yfree := 14 }
def Psi26 : List (VV × List (VV × VV) × List VV) := []
def Om26 : Finset (Finset VV) := {{vx 0, vx 1, vx 2, vx 3, vx 4}}
def bw26 : List (BW VV) := [⟨{vx 0, vx 1, vx 2, vx 3, vx 4}, [{vx 0, vx 1, vx 2}, {vx 3}, {vx 4}], [vx 0, vx 3, vx 4], [vx 3, vx 4, vx 1], vx 0⟩]
def So26 : Finset VV := {vx 0, vx 1, vx 2, vx 3, vx 4, vx 5}
def Si26 : Finset VV := ∅
def NT26 : VV → Finset VV := lk [(vx 0, {vx 0, vx 1, vx 2}), (vx 1, {vx 0, vx 1, vx 2}), (vx 2, {vx 0, vx 1, vx 2}), (vx 3, {vx 3}), (vx 4, {vx 4}), (vx 5, {vx 5})] ∅
def EL0_26 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)]
def EL1_26 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)]
def A0_26 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 1, [(vx 0, vx 3)]), (vx 1, [(vx 0, vx 3), (vx 3, vx 4)]), (vx 1, [(vx 1, vx 4)]), (vx 1, [(vx 1, vx 4), (vx 4, vx 3)]), (vx 5, [])]
def A1_26 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 1, [(vx 0, vx 3)]), (vx 1, [(vx 0, vx 3), (vx 3, vx 4)]), (vx 1, [(vx 1, vx 4)]), (vx 1, [(vx 1, vx 4), (vx 4, vx 3)]), (vx 5, [])]
def T27 : Tab VV := { M := {s(vx 0, vx 2), s(vx 3, vx 4)}, Ω := {{vx 0, vx 1, vx 2}, {vx 0, vx 1, vx 2, vx 3, vx 4}}, EB := lk [({vx 0, vx 1, vx 2}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)}), ({vx 0, vx 1, vx 2, vx 3, vx 4}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)})] ∅, y := lk [(vx 0, 31), (vx 1, 15), (vx 2, 31), (vx 3, 91), (vx 4, 43), (vx 5, 15)] 0, z := lk [({vx 0, vx 1, vx 2}, 216), ({vx 0, vx 1, vx 2, vx 3, vx 4}, 6)] 0, yfree := 15 }
def Psi27 : List (VV × List (VV × VV) × List VV) := []
def Om27 : Finset (Finset VV) := ∅
def bw27 : List (BW VV) := []
def So27 : Finset VV := {vx 0, vx 1, vx 2, vx 3, vx 4, vx 5}
def Si27 : Finset VV := ∅
def NT27 : VV → Finset VV := lk [(vx 0, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 1, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 2, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 3, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 4, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 5, {vx 5})] ∅
def EL0_27 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)]
def EL1_27 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)]
def A0_27 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 5, [])]
def A1_27 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 5, [])]
def T28 : Tab VV := { M := {s(vx 0, vx 2), s(vx 3, vx 4)}, Ω := {{vx 0, vx 1, vx 2}, {vx 0, vx 1, vx 2, vx 3, vx 4}}, EB := lk [({vx 0, vx 1, vx 2}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)}), ({vx 0, vx 1, vx 2, vx 3, vx 4}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)})] ∅, y := lk [(vx 0, 30), (vx 1, 14), (vx 2, 30), (vx 3, 90), (vx 4, 42), (vx 5, 14)] 0, z := lk [({vx 0, vx 1, vx 2}, 216), ({vx 0, vx 1, vx 2, vx 3, vx 4}, 8)] 0, yfree := 14 }
def Psi28 : List (VV × List (VV × VV) × List VV) := []
def Om28 : Finset (Finset VV) := ∅
def bw28 : List (BW VV) := []
def So28 : Finset VV := {vx 0, vx 1, vx 2, vx 3, vx 4, vx 5}
def Si28 : Finset VV := ∅
def NT28 : VV → Finset VV := lk [(vx 0, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 1, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 2, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 3, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 4, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 5, {vx 5})] ∅
def EL0_28 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)]
def EL1_28 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)]
def A0_28 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 5, [])]
def A1_28 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 5, [])]
def T29 : Tab VV := { M := {s(vx 0, vx 2), s(vx 3, vx 4)}, Ω := {{vx 0, vx 1, vx 2}, {vx 0, vx 1, vx 2, vx 3, vx 4}}, EB := lk [({vx 0, vx 1, vx 2}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)}), ({vx 0, vx 1, vx 2, vx 3, vx 4}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)})] ∅, y := lk [(vx 0, 29), (vx 1, 13), (vx 2, 29), (vx 3, 89), (vx 4, 41), (vx 5, 13)] 0, z := lk [({vx 0, vx 1, vx 2}, 216), ({vx 0, vx 1, vx 2, vx 3, vx 4}, 10)] 0, yfree := 13 }
def Psi29 : List (VV × List (VV × VV) × List VV) := []
def Om29 : Finset (Finset VV) := ∅
def bw29 : List (BW VV) := []
def So29 : Finset VV := {vx 0, vx 1, vx 2, vx 3, vx 4, vx 5}
def Si29 : Finset VV := ∅
def NT29 : VV → Finset VV := lk [(vx 0, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 1, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 2, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 3, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 4, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 5, {vx 5})] ∅
def EL0_29 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)]
def EL1_29 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)]
def A0_29 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 5, [])]
def A1_29 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 5, [])]
def T30 : Tab VV := { M := {s(vx 0, vx 2), s(vx 3, vx 4)}, Ω := {{vx 0, vx 1, vx 2}, {vx 0, vx 1, vx 2, vx 3, vx 4}}, EB := lk [({vx 0, vx 1, vx 2}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)}), ({vx 0, vx 1, vx 2, vx 3, vx 4}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)})] ∅, y := lk [(vx 0, 28), (vx 1, 12), (vx 2, 28), (vx 3, 88), (vx 4, 40), (vx 5, 12)] 0, z := lk [({vx 0, vx 1, vx 2}, 216), ({vx 0, vx 1, vx 2, vx 3, vx 4}, 12)] 0, yfree := 12 }
def Psi30 : List (VV × List (VV × VV) × List VV) := []
def Om30 : Finset (Finset VV) := ∅
def bw30 : List (BW VV) := []
def So30 : Finset VV := {vx 0, vx 1, vx 2, vx 3, vx 4, vx 5}
def Si30 : Finset VV := ∅
def NT30 : VV → Finset VV := lk [(vx 0, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 1, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 2, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 3, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 4, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 5, {vx 5})] ∅
def EL0_30 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)]
def EL1_30 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)]
def A0_30 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 5, [])]
def A1_30 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 5, [])]
def T31 : Tab VV := { M := {s(vx 0, vx 2), s(vx 3, vx 4)}, Ω := {{vx 0, vx 1, vx 2}, {vx 0, vx 1, vx 2, vx 3, vx 4}}, EB := lk [({vx 0, vx 1, vx 2}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)}), ({vx 0, vx 1, vx 2, vx 3, vx 4}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)})] ∅, y := lk [(vx 0, 27), (vx 1, 11), (vx 2, 27), (vx 3, 87), (vx 4, 39), (vx 5, 11)] 0, z := lk [({vx 0, vx 1, vx 2}, 216), ({vx 0, vx 1, vx 2, vx 3, vx 4}, 14)] 0, yfree := 11 }
def Psi31 : List (VV × List (VV × VV) × List VV) := []
def Om31 : Finset (Finset VV) := ∅
def bw31 : List (BW VV) := []
def So31 : Finset VV := {vx 0, vx 1, vx 2, vx 3, vx 4, vx 5}
def Si31 : Finset VV := ∅
def NT31 : VV → Finset VV := lk [(vx 0, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 1, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 2, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 3, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 4, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 5, {vx 5})] ∅
def EL0_31 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)]
def EL1_31 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)]
def A0_31 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 5, [])]
def A1_31 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 5, [])]
def T32 : Tab VV := { M := {s(vx 0, vx 2), s(vx 3, vx 4)}, Ω := {{vx 0, vx 1, vx 2}, {vx 0, vx 1, vx 2, vx 3, vx 4}}, EB := lk [({vx 0, vx 1, vx 2}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)}), ({vx 0, vx 1, vx 2, vx 3, vx 4}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)})] ∅, y := lk [(vx 0, 26), (vx 1, 10), (vx 2, 26), (vx 3, 86), (vx 4, 38), (vx 5, 10)] 0, z := lk [({vx 0, vx 1, vx 2}, 216), ({vx 0, vx 1, vx 2, vx 3, vx 4}, 16)] 0, yfree := 10 }
def Psi32 : List (VV × List (VV × VV) × List VV) := []
def Om32 : Finset (Finset VV) := ∅
def bw32 : List (BW VV) := []
def So32 : Finset VV := {vx 0, vx 1, vx 2, vx 3, vx 4, vx 5}
def Si32 : Finset VV := ∅
def NT32 : VV → Finset VV := lk [(vx 0, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 1, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 2, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 3, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 4, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 5, {vx 5})] ∅
def EL0_32 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)]
def EL1_32 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)]
def A0_32 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 5, [])]
def A1_32 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 5, [])]
def T33 : Tab VV := { M := {s(vx 0, vx 2), s(vx 3, vx 4)}, Ω := {{vx 0, vx 1, vx 2}, {vx 0, vx 1, vx 2, vx 3, vx 4}}, EB := lk [({vx 0, vx 1, vx 2}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)}), ({vx 0, vx 1, vx 2, vx 3, vx 4}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)})] ∅, y := lk [(vx 0, 25), (vx 1, 9), (vx 2, 25), (vx 3, 85), (vx 4, 37), (vx 5, 9)] 0, z := lk [({vx 0, vx 1, vx 2}, 216), ({vx 0, vx 1, vx 2, vx 3, vx 4}, 18)] 0, yfree := 9 }
def Psi33 : List (VV × List (VV × VV) × List VV) := []
def Om33 : Finset (Finset VV) := ∅
def bw33 : List (BW VV) := []
def So33 : Finset VV := {vx 0, vx 1, vx 2, vx 3, vx 4, vx 5}
def Si33 : Finset VV := ∅
def NT33 : VV → Finset VV := lk [(vx 0, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 1, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 2, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 3, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 4, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 5, {vx 5})] ∅
def EL0_33 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)]
def EL1_33 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)]
def A0_33 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 5, [])]
def A1_33 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 5, [])]
def T34 : Tab VV := { M := {s(vx 0, vx 2), s(vx 3, vx 4)}, Ω := {{vx 0, vx 1, vx 2}, {vx 0, vx 1, vx 2, vx 3, vx 4}}, EB := lk [({vx 0, vx 1, vx 2}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)}), ({vx 0, vx 1, vx 2, vx 3, vx 4}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)})] ∅, y := lk [(vx 0, 24), (vx 1, 8), (vx 2, 24), (vx 3, 84), (vx 4, 36), (vx 5, 8)] 0, z := lk [({vx 0, vx 1, vx 2}, 216), ({vx 0, vx 1, vx 2, vx 3, vx 4}, 20)] 0, yfree := 8 }
def Psi34 : List (VV × List (VV × VV) × List VV) := []
def Om34 : Finset (Finset VV) := ∅
def bw34 : List (BW VV) := []
def So34 : Finset VV := {vx 0, vx 1, vx 2, vx 3, vx 4, vx 5}
def Si34 : Finset VV := ∅
def NT34 : VV → Finset VV := lk [(vx 0, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 1, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 2, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 3, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 4, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 5, {vx 5})] ∅
def EL0_34 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)]
def EL1_34 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)]
def A0_34 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 5, [])]
def A1_34 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 5, [])]
def T35 : Tab VV := { M := {s(vx 0, vx 2), s(vx 3, vx 4)}, Ω := {{vx 0, vx 1, vx 2}, {vx 0, vx 1, vx 2, vx 3, vx 4}}, EB := lk [({vx 0, vx 1, vx 2}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)}), ({vx 0, vx 1, vx 2, vx 3, vx 4}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)})] ∅, y := lk [(vx 0, 23), (vx 1, 7), (vx 2, 23), (vx 3, 83), (vx 4, 35), (vx 5, 7)] 0, z := lk [({vx 0, vx 1, vx 2}, 216), ({vx 0, vx 1, vx 2, vx 3, vx 4}, 22)] 0, yfree := 7 }
def Psi35 : List (VV × List (VV × VV) × List VV) := []
def Om35 : Finset (Finset VV) := ∅
def bw35 : List (BW VV) := []
def So35 : Finset VV := {vx 0, vx 1, vx 2, vx 3, vx 4, vx 5}
def Si35 : Finset VV := ∅
def NT35 : VV → Finset VV := lk [(vx 0, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 1, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 2, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 3, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 4, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 5, {vx 5})] ∅
def EL0_35 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)]
def EL1_35 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)]
def A0_35 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 5, [])]
def A1_35 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 5, [])]
def T36 : Tab VV := { M := {s(vx 0, vx 3), s(vx 1, vx 4), s(vx 2, vx 5)}, Ω := {{vx 0, vx 1, vx 2}, {vx 0, vx 1, vx 2, vx 3, vx 4}}, EB := lk [({vx 0, vx 1, vx 2}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)}), ({vx 0, vx 1, vx 2, vx 3, vx 4}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)})] ∅, y := lk [(vx 0, 23), (vx 1, 7), (vx 2, 23), (vx 3, 83), (vx 4, 35), (vx 5, 7)] 0, z := lk [({vx 0, vx 1, vx 2}, 216), ({vx 0, vx 1, vx 2, vx 3, vx 4}, 22)] 0, yfree := 6 }
def Psi36 : List (VV × List (VV × VV) × List VV) := [(vx 5, [(vx 5, vx 2)], [vx 1, vx 4, vx 3, vx 0, vx 2, vx 5])]
def Om36 : Finset (Finset VV) := ∅
def bw36 : List (BW VV) := []
def So36 : Finset VV := ∅
def Si36 : Finset VV := ∅
def NT36 : VV → Finset VV := lk [(vx 0, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 1, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 2, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 3, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 4, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 5, {vx 5})] ∅
def EL0_36 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 2, vx 5), s(vx 3, vx 4)]
def EL1_36 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)]
def A0_36 : List (VV × List (VV × VV)) := [(vx 1, []), (vx 1, [(vx 2, vx 5)]), (vx 5, []), (vx 5, [(vx 5, vx 2)])]
def A1_36 : List (VV × List (VV × VV)) := []
def T37 : Tab VV := { M := {s(vx 0, vx 3), s(vx 1, vx 4), s(vx 2, vx 5)}, Ω := {{vx 0, vx 1, vx 2}, {vx 0, vx 1, vx 2, vx 3, vx 4}}, EB := lk [({vx 0, vx 1, vx 2}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)}), ({vx 0, vx 1, vx 2, vx 3, vx 4}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)})] ∅, y := lk [(vx 0, 23), (vx 1, 7), (vx 2, 23), (vx 3, 83), (vx 4, 35), (vx 5, 7)] 0, z := lk [({vx 0, vx 1, vx 2}, 216), ({vx 0, vx 1, vx 2, vx 3, vx 4}, 22)] 0, yfree := 5 }
def Psi37 : List (VV × List (VV × VV) × List VV) := []
def Om37 : Finset (Finset VV) := ∅
def bw37 : List (BW VV) := []
def So37 : Finset VV := ∅
def Si37 : Finset VV := ∅
def NT37 : VV → Finset VV := lk [(vx 0, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 1, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 2, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 3, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 4, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 5, {vx 5})] ∅
def EL0_37 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)]
def EL1_37 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)]
def A0_37 : List (VV × List (VV × VV)) := []
def A1_37 : List (VV × List (VV × VV)) := []
def T38 : Tab VV := { M := {s(vx 0, vx 3), s(vx 1, vx 4), s(vx 2, vx 5)}, Ω := {{vx 0, vx 1, vx 2}, {vx 0, vx 1, vx 2, vx 3, vx 4}}, EB := lk [({vx 0, vx 1, vx 2}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)}), ({vx 0, vx 1, vx 2, vx 3, vx 4}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)})] ∅, y := lk [(vx 0, 23), (vx 1, 7), (vx 2, 23), (vx 3, 83), (vx 4, 35), (vx 5, 7)] 0, z := lk [({vx 0, vx 1, vx 2}, 216), ({vx 0, vx 1, vx 2, vx 3, vx 4}, 22)] 0, yfree := 4 }
def Psi38 : List (VV × List (VV × VV) × List VV) := []
def Om38 : Finset (Finset VV) := ∅
def bw38 : List (BW VV) := []
def So38 : Finset VV := ∅
def Si38 : Finset VV := ∅
def NT38 : VV → Finset VV := lk [(vx 0, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 1, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 2, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 3, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 4, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 5, {vx 5})] ∅
def EL0_38 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)]
def EL1_38 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)]
def A0_38 : List (VV × List (VV × VV)) := []
def A1_38 : List (VV × List (VV × VV)) := []
def T39 : Tab VV := { M := {s(vx 0, vx 3), s(vx 1, vx 4), s(vx 2, vx 5)}, Ω := {{vx 0, vx 1, vx 2}, {vx 0, vx 1, vx 2, vx 3, vx 4}}, EB := lk [({vx 0, vx 1, vx 2}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)}), ({vx 0, vx 1, vx 2, vx 3, vx 4}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)})] ∅, y := lk [(vx 0, 23), (vx 1, 7), (vx 2, 23), (vx 3, 83), (vx 4, 35), (vx 5, 7)] 0, z := lk [({vx 0, vx 1, vx 2}, 216), ({vx 0, vx 1, vx 2, vx 3, vx 4}, 22)] 0, yfree := 3 }
def Psi39 : List (VV × List (VV × VV) × List VV) := []
def Om39 : Finset (Finset VV) := ∅
def bw39 : List (BW VV) := []
def So39 : Finset VV := ∅
def Si39 : Finset VV := ∅
def NT39 : VV → Finset VV := lk [(vx 0, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 1, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 2, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 3, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 4, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 5, {vx 5})] ∅
def EL0_39 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)]
def EL1_39 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)]
def A0_39 : List (VV × List (VV × VV)) := []
def A1_39 : List (VV × List (VV × VV)) := []
def T40 : Tab VV := { M := {s(vx 0, vx 3), s(vx 1, vx 4), s(vx 2, vx 5)}, Ω := {{vx 0, vx 1, vx 2}, {vx 0, vx 1, vx 2, vx 3, vx 4}}, EB := lk [({vx 0, vx 1, vx 2}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)}), ({vx 0, vx 1, vx 2, vx 3, vx 4}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)})] ∅, y := lk [(vx 0, 23), (vx 1, 7), (vx 2, 23), (vx 3, 83), (vx 4, 35), (vx 5, 7)] 0, z := lk [({vx 0, vx 1, vx 2}, 216), ({vx 0, vx 1, vx 2, vx 3, vx 4}, 22)] 0, yfree := 2 }
def Psi40 : List (VV × List (VV × VV) × List VV) := []
def Om40 : Finset (Finset VV) := ∅
def bw40 : List (BW VV) := []
def So40 : Finset VV := ∅
def Si40 : Finset VV := ∅
def NT40 : VV → Finset VV := lk [(vx 0, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 1, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 2, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 3, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 4, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 5, {vx 5})] ∅
def EL0_40 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)]
def EL1_40 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)]
def A0_40 : List (VV × List (VV × VV)) := []
def A1_40 : List (VV × List (VV × VV)) := []
def T41 : Tab VV := { M := {s(vx 0, vx 3), s(vx 1, vx 4), s(vx 2, vx 5)}, Ω := {{vx 0, vx 1, vx 2}, {vx 0, vx 1, vx 2, vx 3, vx 4}}, EB := lk [({vx 0, vx 1, vx 2}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)}), ({vx 0, vx 1, vx 2, vx 3, vx 4}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)})] ∅, y := lk [(vx 0, 23), (vx 1, 7), (vx 2, 23), (vx 3, 83), (vx 4, 35), (vx 5, 7)] 0, z := lk [({vx 0, vx 1, vx 2}, 216), ({vx 0, vx 1, vx 2, vx 3, vx 4}, 22)] 0, yfree := 1 }
def Psi41 : List (VV × List (VV × VV) × List VV) := []
def Om41 : Finset (Finset VV) := ∅
def bw41 : List (BW VV) := []
def So41 : Finset VV := ∅
def Si41 : Finset VV := ∅
def NT41 : VV → Finset VV := lk [(vx 0, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 1, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 2, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 3, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 4, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 5, {vx 5})] ∅
def EL0_41 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)]
def EL1_41 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)]
def A0_41 : List (VV × List (VV × VV)) := []
def A1_41 : List (VV × List (VV × VV)) := []
def T42 : Tab VV := { M := {s(vx 0, vx 3), s(vx 1, vx 4), s(vx 2, vx 5)}, Ω := {{vx 0, vx 1, vx 2}, {vx 0, vx 1, vx 2, vx 3, vx 4}}, EB := lk [({vx 0, vx 1, vx 2}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 1, vx 2)}), ({vx 0, vx 1, vx 2, vx 3, vx 4}, {s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)})] ∅, y := lk [(vx 0, 23), (vx 1, 7), (vx 2, 23), (vx 3, 83), (vx 4, 35), (vx 5, 7)] 0, z := lk [({vx 0, vx 1, vx 2}, 216), ({vx 0, vx 1, vx 2, vx 3, vx 4}, 22)] 0, yfree := 0 }
def Psi42 : List (VV × List (VV × VV) × List VV) := []
def Om42 : Finset (Finset VV) := ∅
def bw42 : List (BW VV) := []
def So42 : Finset VV := ∅
def Si42 : Finset VV := ∅
def NT42 : VV → Finset VV := lk [(vx 0, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 1, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 2, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 3, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 4, {vx 0, vx 1, vx 2, vx 3, vx 4}), (vx 5, {vx 5})] ∅
def EL0_42 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)]
def EL1_42 : List (Sym2 VV) := [s(vx 0, vx 1), s(vx 0, vx 2), s(vx 0, vx 3), s(vx 1, vx 2), s(vx 1, vx 4), s(vx 3, vx 4)]
def A0_42 : List (VV × List (VV × VV)) := []
def A1_42 : List (VV × List (VV × VV)) := []


theorem T0_y : ∀ v : VV.{u}, T0.y v = 120 := by decide +kernel

theorem m0 : Matches uu (initState Pc : State VV.{u}) T0 := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · funext v; rw [T0_y]; unfold initState; simp only; rw [Pc_d0]; unfold Params.N Pc uu; norm_num
  · funext B; show (0:ℝ) = _; simp [T0, lk]
  · show _ = ((120 : ℤ) : ℝ) * uu; unfold initState; simp only; rw [Pc_d0]; unfold Params.N Pc uu; norm_num

noncomputable def S1 : State VV.{u} := nextSt uu (initState Pc : State VV.{u}) T1 Psi1 Om1 T1.EB 0
theorem m1 : Matches uu (S1 : State VV.{u}) T1 := matches_next _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem it1 : Iter Pc Gc (elig310 Pc Gc wc) 0 (initState Pc : State VV.{u}) (S1 : State VV.{u}) :=
  iter_sound Pc Gc wc 0 uu_pos Pc_d0 (Pc_w 0) (Pc_sc 0 (by omega)) vsL_complete m0
    (hI := 8) (bw := bw1) (Sout := So1) (Sin := Si1) (NT := NT1) (EL₀ := EL0_1) (EL₁ := EL1_1)
    (A₀ := A0_1) (A₁ := A1_1) (by decide +kernel)
noncomputable def S2 : State VV.{u} := nextSt uu (S1 : State VV.{u}) T2 Psi2 Om2 T2.EB 0
theorem m2 : Matches uu (S2 : State VV.{u}) T2 := matches_next _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem it2 : Iter Pc Gc (elig310 Pc Gc wc) 0 (S1 : State VV.{u}) (S2 : State VV.{u}) :=
  iter_sound Pc Gc wc 0 uu_pos Pc_d0 (Pc_w 0) (Pc_sc 0 (by omega)) vsL_complete m1
    (hI := 8) (bw := bw2) (Sout := So2) (Sin := Si2) (NT := NT2) (EL₀ := EL0_2) (EL₁ := EL1_2)
    (A₀ := A0_2) (A₁ := A1_2) (by decide +kernel)
noncomputable def S3 : State VV.{u} := nextSt uu (S2 : State VV.{u}) T3 Psi3 Om3 T3.EB 0
theorem m3 : Matches uu (S3 : State VV.{u}) T3 := matches_next _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem it3 : Iter Pc Gc (elig310 Pc Gc wc) 0 (S2 : State VV.{u}) (S3 : State VV.{u}) :=
  iter_sound Pc Gc wc 0 uu_pos Pc_d0 (Pc_w 0) (Pc_sc 0 (by omega)) vsL_complete m2
    (hI := 8) (bw := bw3) (Sout := So3) (Sin := Si3) (NT := NT3) (EL₀ := EL0_3) (EL₁ := EL1_3)
    (A₀ := A0_3) (A₁ := A1_3) (by decide +kernel)
noncomputable def S4 : State VV.{u} := nextSt uu (S3 : State VV.{u}) T4 Psi4 Om4 T4.EB 0
theorem m4 : Matches uu (S4 : State VV.{u}) T4 := matches_next _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem it4 : Iter Pc Gc (elig310 Pc Gc wc) 0 (S3 : State VV.{u}) (S4 : State VV.{u}) :=
  iter_sound Pc Gc wc 0 uu_pos Pc_d0 (Pc_w 0) (Pc_sc 0 (by omega)) vsL_complete m3
    (hI := 8) (bw := bw4) (Sout := So4) (Sin := Si4) (NT := NT4) (EL₀ := EL0_4) (EL₁ := EL1_4)
    (A₀ := A0_4) (A₁ := A1_4) (by decide +kernel)
noncomputable def S5 : State VV.{u} := nextSt uu (S4 : State VV.{u}) T5 Psi5 Om5 T5.EB 0
theorem m5 : Matches uu (S5 : State VV.{u}) T5 := matches_next _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem it5 : Iter Pc Gc (elig310 Pc Gc wc) 0 (S4 : State VV.{u}) (S5 : State VV.{u}) :=
  iter_sound Pc Gc wc 0 uu_pos Pc_d0 (Pc_w 0) (Pc_sc 0 (by omega)) vsL_complete m4
    (hI := 8) (bw := bw5) (Sout := So5) (Sin := Si5) (NT := NT5) (EL₀ := EL0_5) (EL₁ := EL1_5)
    (A₀ := A0_5) (A₁ := A1_5) (by decide +kernel)
noncomputable def S6 : State VV.{u} := nextSt uu (S5 : State VV.{u}) T6 Psi6 Om6 T6.EB 0
theorem m6 : Matches uu (S6 : State VV.{u}) T6 := matches_next _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem it6 : Iter Pc Gc (elig310 Pc Gc wc) 0 (S5 : State VV.{u}) (S6 : State VV.{u}) :=
  iter_sound Pc Gc wc 0 uu_pos Pc_d0 (Pc_w 0) (Pc_sc 0 (by omega)) vsL_complete m5
    (hI := 8) (bw := bw6) (Sout := So6) (Sin := Si6) (NT := NT6) (EL₀ := EL0_6) (EL₁ := EL1_6)
    (A₀ := A0_6) (A₁ := A1_6) (by decide +kernel)
noncomputable def S7 : State VV.{u} := nextSt uu (S6 : State VV.{u}) T7 Psi7 Om7 T7.EB 0
theorem m7 : Matches uu (S7 : State VV.{u}) T7 := matches_next _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem it7 : Iter Pc Gc (elig310 Pc Gc wc) 0 (S6 : State VV.{u}) (S7 : State VV.{u}) :=
  iter_sound Pc Gc wc 0 uu_pos Pc_d0 (Pc_w 0) (Pc_sc 0 (by omega)) vsL_complete m6
    (hI := 8) (bw := bw7) (Sout := So7) (Sin := Si7) (NT := NT7) (EL₀ := EL0_7) (EL₁ := EL1_7)
    (A₀ := A0_7) (A₁ := A1_7) (by decide +kernel)
noncomputable def S8 : State VV.{u} := nextSt uu (S7 : State VV.{u}) T8 Psi8 Om8 T8.EB 0
theorem m8 : Matches uu (S8 : State VV.{u}) T8 := matches_next _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem it8 : Iter Pc Gc (elig310 Pc Gc wc) 0 (S7 : State VV.{u}) (S8 : State VV.{u}) :=
  iter_sound Pc Gc wc 0 uu_pos Pc_d0 (Pc_w 0) (Pc_sc 0 (by omega)) vsL_complete m7
    (hI := 8) (bw := bw8) (Sout := So8) (Sin := Si8) (NT := NT8) (EL₀ := EL0_8) (EL₁ := EL1_8)
    (A₀ := A0_8) (A₁ := A1_8) (by decide +kernel)
noncomputable def SP1 : State VV.{u} := prepare Pc 0 S8
def TP1 : Tab VV.{u} := tabPrep T8 8
theorem mP1 : Matches uu (SP1 : State VV.{u}) TP1 := matches_prep m8 Pc_d1
noncomputable def S9 : State VV.{u} := nextSt uu (SP1 : State VV.{u}) T9 Psi9 Om9 T9.EB 1
theorem m9 : Matches uu (S9 : State VV.{u}) T9 := matches_next _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem it9 : Iter Pc Gc (elig310 Pc Gc wc) 1 (SP1 : State VV.{u}) (S9 : State VV.{u}) :=
  iter_sound Pc Gc wc 1 uu_pos Pc_d1 (Pc_w 1) (Pc_sc 1 (by omega)) vsL_complete mP1
    (hI := 4) (bw := bw9) (Sout := So9) (Sin := Si9) (NT := NT9) (EL₀ := EL0_9) (EL₁ := EL1_9)
    (A₀ := A0_9) (A₁ := A1_9) (by decide +kernel)
noncomputable def S10 : State VV.{u} := nextSt uu (S9 : State VV.{u}) T10 Psi10 Om10 T10.EB 1
theorem m10 : Matches uu (S10 : State VV.{u}) T10 := matches_next _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem it10 : Iter Pc Gc (elig310 Pc Gc wc) 1 (S9 : State VV.{u}) (S10 : State VV.{u}) :=
  iter_sound Pc Gc wc 1 uu_pos Pc_d1 (Pc_w 1) (Pc_sc 1 (by omega)) vsL_complete m9
    (hI := 4) (bw := bw10) (Sout := So10) (Sin := Si10) (NT := NT10) (EL₀ := EL0_10) (EL₁ := EL1_10)
    (A₀ := A0_10) (A₁ := A1_10) (by decide +kernel)
noncomputable def S11 : State VV.{u} := nextSt uu (S10 : State VV.{u}) T11 Psi11 Om11 T11.EB 1
theorem m11 : Matches uu (S11 : State VV.{u}) T11 := matches_next _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem it11 : Iter Pc Gc (elig310 Pc Gc wc) 1 (S10 : State VV.{u}) (S11 : State VV.{u}) :=
  iter_sound Pc Gc wc 1 uu_pos Pc_d1 (Pc_w 1) (Pc_sc 1 (by omega)) vsL_complete m10
    (hI := 4) (bw := bw11) (Sout := So11) (Sin := Si11) (NT := NT11) (EL₀ := EL0_11) (EL₁ := EL1_11)
    (A₀ := A0_11) (A₁ := A1_11) (by decide +kernel)
noncomputable def S12 : State VV.{u} := nextSt uu (S11 : State VV.{u}) T12 Psi12 Om12 T12.EB 1
theorem m12 : Matches uu (S12 : State VV.{u}) T12 := matches_next _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem it12 : Iter Pc Gc (elig310 Pc Gc wc) 1 (S11 : State VV.{u}) (S12 : State VV.{u}) :=
  iter_sound Pc Gc wc 1 uu_pos Pc_d1 (Pc_w 1) (Pc_sc 1 (by omega)) vsL_complete m11
    (hI := 4) (bw := bw12) (Sout := So12) (Sin := Si12) (NT := NT12) (EL₀ := EL0_12) (EL₁ := EL1_12)
    (A₀ := A0_12) (A₁ := A1_12) (by decide +kernel)
noncomputable def S13 : State VV.{u} := nextSt uu (S12 : State VV.{u}) T13 Psi13 Om13 T13.EB 1
theorem m13 : Matches uu (S13 : State VV.{u}) T13 := matches_next _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem it13 : Iter Pc Gc (elig310 Pc Gc wc) 1 (S12 : State VV.{u}) (S13 : State VV.{u}) :=
  iter_sound Pc Gc wc 1 uu_pos Pc_d1 (Pc_w 1) (Pc_sc 1 (by omega)) vsL_complete m12
    (hI := 4) (bw := bw13) (Sout := So13) (Sin := Si13) (NT := NT13) (EL₀ := EL0_13) (EL₁ := EL1_13)
    (A₀ := A0_13) (A₁ := A1_13) (by decide +kernel)
noncomputable def S14 : State VV.{u} := nextSt uu (S13 : State VV.{u}) T14 Psi14 Om14 T14.EB 1
theorem m14 : Matches uu (S14 : State VV.{u}) T14 := matches_next _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem it14 : Iter Pc Gc (elig310 Pc Gc wc) 1 (S13 : State VV.{u}) (S14 : State VV.{u}) :=
  iter_sound Pc Gc wc 1 uu_pos Pc_d1 (Pc_w 1) (Pc_sc 1 (by omega)) vsL_complete m13
    (hI := 4) (bw := bw14) (Sout := So14) (Sin := Si14) (NT := NT14) (EL₀ := EL0_14) (EL₁ := EL1_14)
    (A₀ := A0_14) (A₁ := A1_14) (by decide +kernel)
noncomputable def S15 : State VV.{u} := nextSt uu (S14 : State VV.{u}) T15 Psi15 Om15 T15.EB 1
theorem m15 : Matches uu (S15 : State VV.{u}) T15 := matches_next _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem it15 : Iter Pc Gc (elig310 Pc Gc wc) 1 (S14 : State VV.{u}) (S15 : State VV.{u}) :=
  iter_sound Pc Gc wc 1 uu_pos Pc_d1 (Pc_w 1) (Pc_sc 1 (by omega)) vsL_complete m14
    (hI := 4) (bw := bw15) (Sout := So15) (Sin := Si15) (NT := NT15) (EL₀ := EL0_15) (EL₁ := EL1_15)
    (A₀ := A0_15) (A₁ := A1_15) (by decide +kernel)
noncomputable def S16 : State VV.{u} := nextSt uu (S15 : State VV.{u}) T16 Psi16 Om16 T16.EB 1
theorem m16 : Matches uu (S16 : State VV.{u}) T16 := matches_next _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem it16 : Iter Pc Gc (elig310 Pc Gc wc) 1 (S15 : State VV.{u}) (S16 : State VV.{u}) :=
  iter_sound Pc Gc wc 1 uu_pos Pc_d1 (Pc_w 1) (Pc_sc 1 (by omega)) vsL_complete m15
    (hI := 4) (bw := bw16) (Sout := So16) (Sin := Si16) (NT := NT16) (EL₀ := EL0_16) (EL₁ := EL1_16)
    (A₀ := A0_16) (A₁ := A1_16) (by decide +kernel)
noncomputable def S17 : State VV.{u} := nextSt uu (S16 : State VV.{u}) T17 Psi17 Om17 T17.EB 1
theorem m17 : Matches uu (S17 : State VV.{u}) T17 := matches_next _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem it17 : Iter Pc Gc (elig310 Pc Gc wc) 1 (S16 : State VV.{u}) (S17 : State VV.{u}) :=
  iter_sound Pc Gc wc 1 uu_pos Pc_d1 (Pc_w 1) (Pc_sc 1 (by omega)) vsL_complete m16
    (hI := 4) (bw := bw17) (Sout := So17) (Sin := Si17) (NT := NT17) (EL₀ := EL0_17) (EL₁ := EL1_17)
    (A₀ := A0_17) (A₁ := A1_17) (by decide +kernel)
noncomputable def SP2 : State VV.{u} := prepare Pc 1 S17
def TP2 : Tab VV.{u} := tabPrep T17 4
theorem mP2 : Matches uu (SP2 : State VV.{u}) TP2 := matches_prep m17 Pc_d2
noncomputable def S18 : State VV.{u} := nextSt uu (SP2 : State VV.{u}) T18 Psi18 Om18 T18.EB 2
theorem m18 : Matches uu (S18 : State VV.{u}) T18 := matches_next _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem it18 : Iter Pc Gc (elig310 Pc Gc wc) 2 (SP2 : State VV.{u}) (S18 : State VV.{u}) :=
  iter_sound Pc Gc wc 2 uu_pos Pc_d2 (Pc_w 2) (Pc_sc 2 (by omega)) vsL_complete mP2
    (hI := 2) (bw := bw18) (Sout := So18) (Sin := Si18) (NT := NT18) (EL₀ := EL0_18) (EL₁ := EL1_18)
    (A₀ := A0_18) (A₁ := A1_18) (by decide +kernel)
noncomputable def S19 : State VV.{u} := nextSt uu (S18 : State VV.{u}) T19 Psi19 Om19 T19.EB 2
theorem m19 : Matches uu (S19 : State VV.{u}) T19 := matches_next _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem it19 : Iter Pc Gc (elig310 Pc Gc wc) 2 (S18 : State VV.{u}) (S19 : State VV.{u}) :=
  iter_sound Pc Gc wc 2 uu_pos Pc_d2 (Pc_w 2) (Pc_sc 2 (by omega)) vsL_complete m18
    (hI := 2) (bw := bw19) (Sout := So19) (Sin := Si19) (NT := NT19) (EL₀ := EL0_19) (EL₁ := EL1_19)
    (A₀ := A0_19) (A₁ := A1_19) (by decide +kernel)
noncomputable def S20 : State VV.{u} := nextSt uu (S19 : State VV.{u}) T20 Psi20 Om20 T20.EB 2
theorem m20 : Matches uu (S20 : State VV.{u}) T20 := matches_next _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem it20 : Iter Pc Gc (elig310 Pc Gc wc) 2 (S19 : State VV.{u}) (S20 : State VV.{u}) :=
  iter_sound Pc Gc wc 2 uu_pos Pc_d2 (Pc_w 2) (Pc_sc 2 (by omega)) vsL_complete m19
    (hI := 2) (bw := bw20) (Sout := So20) (Sin := Si20) (NT := NT20) (EL₀ := EL0_20) (EL₁ := EL1_20)
    (A₀ := A0_20) (A₁ := A1_20) (by decide +kernel)
noncomputable def S21 : State VV.{u} := nextSt uu (S20 : State VV.{u}) T21 Psi21 Om21 T21.EB 2
theorem m21 : Matches uu (S21 : State VV.{u}) T21 := matches_next _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem it21 : Iter Pc Gc (elig310 Pc Gc wc) 2 (S20 : State VV.{u}) (S21 : State VV.{u}) :=
  iter_sound Pc Gc wc 2 uu_pos Pc_d2 (Pc_w 2) (Pc_sc 2 (by omega)) vsL_complete m20
    (hI := 2) (bw := bw21) (Sout := So21) (Sin := Si21) (NT := NT21) (EL₀ := EL0_21) (EL₁ := EL1_21)
    (A₀ := A0_21) (A₁ := A1_21) (by decide +kernel)
noncomputable def S22 : State VV.{u} := nextSt uu (S21 : State VV.{u}) T22 Psi22 Om22 T22.EB 2
theorem m22 : Matches uu (S22 : State VV.{u}) T22 := matches_next _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem it22 : Iter Pc Gc (elig310 Pc Gc wc) 2 (S21 : State VV.{u}) (S22 : State VV.{u}) :=
  iter_sound Pc Gc wc 2 uu_pos Pc_d2 (Pc_w 2) (Pc_sc 2 (by omega)) vsL_complete m21
    (hI := 2) (bw := bw22) (Sout := So22) (Sin := Si22) (NT := NT22) (EL₀ := EL0_22) (EL₁ := EL1_22)
    (A₀ := A0_22) (A₁ := A1_22) (by decide +kernel)
noncomputable def S23 : State VV.{u} := nextSt uu (S22 : State VV.{u}) T23 Psi23 Om23 T23.EB 2
theorem m23 : Matches uu (S23 : State VV.{u}) T23 := matches_next _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem it23 : Iter Pc Gc (elig310 Pc Gc wc) 2 (S22 : State VV.{u}) (S23 : State VV.{u}) :=
  iter_sound Pc Gc wc 2 uu_pos Pc_d2 (Pc_w 2) (Pc_sc 2 (by omega)) vsL_complete m22
    (hI := 2) (bw := bw23) (Sout := So23) (Sin := Si23) (NT := NT23) (EL₀ := EL0_23) (EL₁ := EL1_23)
    (A₀ := A0_23) (A₁ := A1_23) (by decide +kernel)
noncomputable def S24 : State VV.{u} := nextSt uu (S23 : State VV.{u}) T24 Psi24 Om24 T24.EB 2
theorem m24 : Matches uu (S24 : State VV.{u}) T24 := matches_next _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem it24 : Iter Pc Gc (elig310 Pc Gc wc) 2 (S23 : State VV.{u}) (S24 : State VV.{u}) :=
  iter_sound Pc Gc wc 2 uu_pos Pc_d2 (Pc_w 2) (Pc_sc 2 (by omega)) vsL_complete m23
    (hI := 2) (bw := bw24) (Sout := So24) (Sin := Si24) (NT := NT24) (EL₀ := EL0_24) (EL₁ := EL1_24)
    (A₀ := A0_24) (A₁ := A1_24) (by decide +kernel)
noncomputable def S25 : State VV.{u} := nextSt uu (S24 : State VV.{u}) T25 Psi25 Om25 T25.EB 2
theorem m25 : Matches uu (S25 : State VV.{u}) T25 := matches_next _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem it25 : Iter Pc Gc (elig310 Pc Gc wc) 2 (S24 : State VV.{u}) (S25 : State VV.{u}) :=
  iter_sound Pc Gc wc 2 uu_pos Pc_d2 (Pc_w 2) (Pc_sc 2 (by omega)) vsL_complete m24
    (hI := 2) (bw := bw25) (Sout := So25) (Sin := Si25) (NT := NT25) (EL₀ := EL0_25) (EL₁ := EL1_25)
    (A₀ := A0_25) (A₁ := A1_25) (by decide +kernel)
noncomputable def S26 : State VV.{u} := nextSt uu (S25 : State VV.{u}) T26 Psi26 Om26 T26.EB 2
theorem m26 : Matches uu (S26 : State VV.{u}) T26 := matches_next _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem it26 : Iter Pc Gc (elig310 Pc Gc wc) 2 (S25 : State VV.{u}) (S26 : State VV.{u}) :=
  iter_sound Pc Gc wc 2 uu_pos Pc_d2 (Pc_w 2) (Pc_sc 2 (by omega)) vsL_complete m25
    (hI := 2) (bw := bw26) (Sout := So26) (Sin := Si26) (NT := NT26) (EL₀ := EL0_26) (EL₁ := EL1_26)
    (A₀ := A0_26) (A₁ := A1_26) (by decide +kernel)
noncomputable def SP3 : State VV.{u} := prepare Pc 2 S26
def TP3 : Tab VV.{u} := tabPrep T26 2
theorem mP3 : Matches uu (SP3 : State VV.{u}) TP3 := matches_prep m26 Pc_d3
noncomputable def S27 : State VV.{u} := nextSt uu (SP3 : State VV.{u}) T27 Psi27 Om27 T27.EB 3
theorem m27 : Matches uu (S27 : State VV.{u}) T27 := matches_next _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem it27 : Iter Pc Gc (elig310 Pc Gc wc) 3 (SP3 : State VV.{u}) (S27 : State VV.{u}) :=
  iter_sound Pc Gc wc 3 uu_pos Pc_d3 (Pc_w 3) (Pc_sc 3 (by omega)) vsL_complete mP3
    (hI := 1) (bw := bw27) (Sout := So27) (Sin := Si27) (NT := NT27) (EL₀ := EL0_27) (EL₁ := EL1_27)
    (A₀ := A0_27) (A₁ := A1_27) (by decide +kernel)
noncomputable def S28 : State VV.{u} := nextSt uu (S27 : State VV.{u}) T28 Psi28 Om28 T28.EB 3
theorem m28 : Matches uu (S28 : State VV.{u}) T28 := matches_next _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem it28 : Iter Pc Gc (elig310 Pc Gc wc) 3 (S27 : State VV.{u}) (S28 : State VV.{u}) :=
  iter_sound Pc Gc wc 3 uu_pos Pc_d3 (Pc_w 3) (Pc_sc 3 (by omega)) vsL_complete m27
    (hI := 1) (bw := bw28) (Sout := So28) (Sin := Si28) (NT := NT28) (EL₀ := EL0_28) (EL₁ := EL1_28)
    (A₀ := A0_28) (A₁ := A1_28) (by decide +kernel)
noncomputable def S29 : State VV.{u} := nextSt uu (S28 : State VV.{u}) T29 Psi29 Om29 T29.EB 3
theorem m29 : Matches uu (S29 : State VV.{u}) T29 := matches_next _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem it29 : Iter Pc Gc (elig310 Pc Gc wc) 3 (S28 : State VV.{u}) (S29 : State VV.{u}) :=
  iter_sound Pc Gc wc 3 uu_pos Pc_d3 (Pc_w 3) (Pc_sc 3 (by omega)) vsL_complete m28
    (hI := 1) (bw := bw29) (Sout := So29) (Sin := Si29) (NT := NT29) (EL₀ := EL0_29) (EL₁ := EL1_29)
    (A₀ := A0_29) (A₁ := A1_29) (by decide +kernel)
noncomputable def S30 : State VV.{u} := nextSt uu (S29 : State VV.{u}) T30 Psi30 Om30 T30.EB 3
theorem m30 : Matches uu (S30 : State VV.{u}) T30 := matches_next _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem it30 : Iter Pc Gc (elig310 Pc Gc wc) 3 (S29 : State VV.{u}) (S30 : State VV.{u}) :=
  iter_sound Pc Gc wc 3 uu_pos Pc_d3 (Pc_w 3) (Pc_sc 3 (by omega)) vsL_complete m29
    (hI := 1) (bw := bw30) (Sout := So30) (Sin := Si30) (NT := NT30) (EL₀ := EL0_30) (EL₁ := EL1_30)
    (A₀ := A0_30) (A₁ := A1_30) (by decide +kernel)
noncomputable def S31 : State VV.{u} := nextSt uu (S30 : State VV.{u}) T31 Psi31 Om31 T31.EB 3
theorem m31 : Matches uu (S31 : State VV.{u}) T31 := matches_next _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem it31 : Iter Pc Gc (elig310 Pc Gc wc) 3 (S30 : State VV.{u}) (S31 : State VV.{u}) :=
  iter_sound Pc Gc wc 3 uu_pos Pc_d3 (Pc_w 3) (Pc_sc 3 (by omega)) vsL_complete m30
    (hI := 1) (bw := bw31) (Sout := So31) (Sin := Si31) (NT := NT31) (EL₀ := EL0_31) (EL₁ := EL1_31)
    (A₀ := A0_31) (A₁ := A1_31) (by decide +kernel)
noncomputable def S32 : State VV.{u} := nextSt uu (S31 : State VV.{u}) T32 Psi32 Om32 T32.EB 3
theorem m32 : Matches uu (S32 : State VV.{u}) T32 := matches_next _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem it32 : Iter Pc Gc (elig310 Pc Gc wc) 3 (S31 : State VV.{u}) (S32 : State VV.{u}) :=
  iter_sound Pc Gc wc 3 uu_pos Pc_d3 (Pc_w 3) (Pc_sc 3 (by omega)) vsL_complete m31
    (hI := 1) (bw := bw32) (Sout := So32) (Sin := Si32) (NT := NT32) (EL₀ := EL0_32) (EL₁ := EL1_32)
    (A₀ := A0_32) (A₁ := A1_32) (by decide +kernel)
noncomputable def S33 : State VV.{u} := nextSt uu (S32 : State VV.{u}) T33 Psi33 Om33 T33.EB 3
theorem m33 : Matches uu (S33 : State VV.{u}) T33 := matches_next _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem it33 : Iter Pc Gc (elig310 Pc Gc wc) 3 (S32 : State VV.{u}) (S33 : State VV.{u}) :=
  iter_sound Pc Gc wc 3 uu_pos Pc_d3 (Pc_w 3) (Pc_sc 3 (by omega)) vsL_complete m32
    (hI := 1) (bw := bw33) (Sout := So33) (Sin := Si33) (NT := NT33) (EL₀ := EL0_33) (EL₁ := EL1_33)
    (A₀ := A0_33) (A₁ := A1_33) (by decide +kernel)
noncomputable def S34 : State VV.{u} := nextSt uu (S33 : State VV.{u}) T34 Psi34 Om34 T34.EB 3
theorem m34 : Matches uu (S34 : State VV.{u}) T34 := matches_next _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem it34 : Iter Pc Gc (elig310 Pc Gc wc) 3 (S33 : State VV.{u}) (S34 : State VV.{u}) :=
  iter_sound Pc Gc wc 3 uu_pos Pc_d3 (Pc_w 3) (Pc_sc 3 (by omega)) vsL_complete m33
    (hI := 1) (bw := bw34) (Sout := So34) (Sin := Si34) (NT := NT34) (EL₀ := EL0_34) (EL₁ := EL1_34)
    (A₀ := A0_34) (A₁ := A1_34) (by decide +kernel)
noncomputable def S35 : State VV.{u} := nextSt uu (S34 : State VV.{u}) T35 Psi35 Om35 T35.EB 3
theorem m35 : Matches uu (S35 : State VV.{u}) T35 := matches_next _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem it35 : Iter Pc Gc (elig310 Pc Gc wc) 3 (S34 : State VV.{u}) (S35 : State VV.{u}) :=
  iter_sound Pc Gc wc 3 uu_pos Pc_d3 (Pc_w 3) (Pc_sc 3 (by omega)) vsL_complete m34
    (hI := 1) (bw := bw35) (Sout := So35) (Sin := Si35) (NT := NT35) (EL₀ := EL0_35) (EL₁ := EL1_35)
    (A₀ := A0_35) (A₁ := A1_35) (by decide +kernel)
noncomputable def S36 : State VV.{u} := nextSt uu (S35 : State VV.{u}) T36 Psi36 Om36 T36.EB 3
theorem m36 : Matches uu (S36 : State VV.{u}) T36 := matches_next _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem it36 : Iter Pc Gc (elig310 Pc Gc wc) 3 (S35 : State VV.{u}) (S36 : State VV.{u}) :=
  iter_sound Pc Gc wc 3 uu_pos Pc_d3 (Pc_w 3) (Pc_sc 3 (by omega)) vsL_complete m35
    (hI := 1) (bw := bw36) (Sout := So36) (Sin := Si36) (NT := NT36) (EL₀ := EL0_36) (EL₁ := EL1_36)
    (A₀ := A0_36) (A₁ := A1_36) (by decide +kernel)
noncomputable def S37 : State VV.{u} := nextSt uu (S36 : State VV.{u}) T37 Psi37 Om37 T37.EB 3
theorem m37 : Matches uu (S37 : State VV.{u}) T37 := matches_next _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem it37 : Iter Pc Gc (elig310 Pc Gc wc) 3 (S36 : State VV.{u}) (S37 : State VV.{u}) :=
  iter_sound Pc Gc wc 3 uu_pos Pc_d3 (Pc_w 3) (Pc_sc 3 (by omega)) vsL_complete m36
    (hI := 1) (bw := bw37) (Sout := So37) (Sin := Si37) (NT := NT37) (EL₀ := EL0_37) (EL₁ := EL1_37)
    (A₀ := A0_37) (A₁ := A1_37) (by decide +kernel)
noncomputable def S38 : State VV.{u} := nextSt uu (S37 : State VV.{u}) T38 Psi38 Om38 T38.EB 3
theorem m38 : Matches uu (S38 : State VV.{u}) T38 := matches_next _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem it38 : Iter Pc Gc (elig310 Pc Gc wc) 3 (S37 : State VV.{u}) (S38 : State VV.{u}) :=
  iter_sound Pc Gc wc 3 uu_pos Pc_d3 (Pc_w 3) (Pc_sc 3 (by omega)) vsL_complete m37
    (hI := 1) (bw := bw38) (Sout := So38) (Sin := Si38) (NT := NT38) (EL₀ := EL0_38) (EL₁ := EL1_38)
    (A₀ := A0_38) (A₁ := A1_38) (by decide +kernel)
noncomputable def S39 : State VV.{u} := nextSt uu (S38 : State VV.{u}) T39 Psi39 Om39 T39.EB 3
theorem m39 : Matches uu (S39 : State VV.{u}) T39 := matches_next _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem it39 : Iter Pc Gc (elig310 Pc Gc wc) 3 (S38 : State VV.{u}) (S39 : State VV.{u}) :=
  iter_sound Pc Gc wc 3 uu_pos Pc_d3 (Pc_w 3) (Pc_sc 3 (by omega)) vsL_complete m38
    (hI := 1) (bw := bw39) (Sout := So39) (Sin := Si39) (NT := NT39) (EL₀ := EL0_39) (EL₁ := EL1_39)
    (A₀ := A0_39) (A₁ := A1_39) (by decide +kernel)
noncomputable def S40 : State VV.{u} := nextSt uu (S39 : State VV.{u}) T40 Psi40 Om40 T40.EB 3
theorem m40 : Matches uu (S40 : State VV.{u}) T40 := matches_next _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem it40 : Iter Pc Gc (elig310 Pc Gc wc) 3 (S39 : State VV.{u}) (S40 : State VV.{u}) :=
  iter_sound Pc Gc wc 3 uu_pos Pc_d3 (Pc_w 3) (Pc_sc 3 (by omega)) vsL_complete m39
    (hI := 1) (bw := bw40) (Sout := So40) (Sin := Si40) (NT := NT40) (EL₀ := EL0_40) (EL₁ := EL1_40)
    (A₀ := A0_40) (A₁ := A1_40) (by decide +kernel)
noncomputable def S41 : State VV.{u} := nextSt uu (S40 : State VV.{u}) T41 Psi41 Om41 T41.EB 3
theorem m41 : Matches uu (S41 : State VV.{u}) T41 := matches_next _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem it41 : Iter Pc Gc (elig310 Pc Gc wc) 3 (S40 : State VV.{u}) (S41 : State VV.{u}) :=
  iter_sound Pc Gc wc 3 uu_pos Pc_d3 (Pc_w 3) (Pc_sc 3 (by omega)) vsL_complete m40
    (hI := 1) (bw := bw41) (Sout := So41) (Sin := Si41) (NT := NT41) (EL₀ := EL0_41) (EL₁ := EL1_41)
    (A₀ := A0_41) (A₁ := A1_41) (by decide +kernel)
noncomputable def S42 : State VV.{u} := nextSt uu (S41 : State VV.{u}) T42 Psi42 Om42 T42.EB 3
theorem m42 : Matches uu (S42 : State VV.{u}) T42 := matches_next _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
theorem it42 : Iter Pc Gc (elig310 Pc Gc wc) 3 (S41 : State VV.{u}) (S42 : State VV.{u}) :=
  iter_sound Pc Gc wc 3 uu_pos Pc_d3 (Pc_w 3) (Pc_sc 3 (by omega)) vsL_complete m41
    (hI := 1) (bw := bw42) (Sout := So42) (Sin := Si42) (NT := NT42) (EL₀ := EL0_42) (EL₁ := EL1_42)
    (A₀ := A0_42) (A₁ := A1_42) (by decide +kernel)
theorem sr0_8 : ScaleRun Pc Gc (elig310 Pc Gc wc) 0 S8 S8 := sr_stop uu_pos m8 Pc_t0 (by decide +kernel)
theorem sr0_7 : ScaleRun Pc Gc (elig310 Pc Gc wc) 0 (S7 : State VV.{u}) S8 := sr_step uu_pos m7 Pc_t0 (by decide +kernel) it8 sr0_8
theorem sr0_6 : ScaleRun Pc Gc (elig310 Pc Gc wc) 0 (S6 : State VV.{u}) S8 := sr_step uu_pos m6 Pc_t0 (by decide +kernel) it7 sr0_7
theorem sr0_5 : ScaleRun Pc Gc (elig310 Pc Gc wc) 0 (S5 : State VV.{u}) S8 := sr_step uu_pos m5 Pc_t0 (by decide +kernel) it6 sr0_6
theorem sr0_4 : ScaleRun Pc Gc (elig310 Pc Gc wc) 0 (S4 : State VV.{u}) S8 := sr_step uu_pos m4 Pc_t0 (by decide +kernel) it5 sr0_5
theorem sr0_3 : ScaleRun Pc Gc (elig310 Pc Gc wc) 0 (S3 : State VV.{u}) S8 := sr_step uu_pos m3 Pc_t0 (by decide +kernel) it4 sr0_4
theorem sr0_2 : ScaleRun Pc Gc (elig310 Pc Gc wc) 0 (S2 : State VV.{u}) S8 := sr_step uu_pos m2 Pc_t0 (by decide +kernel) it3 sr0_3
theorem sr0_1 : ScaleRun Pc Gc (elig310 Pc Gc wc) 0 (S1 : State VV.{u}) S8 := sr_step uu_pos m1 Pc_t0 (by decide +kernel) it2 sr0_2
theorem sr0_0 : ScaleRun Pc Gc (elig310 Pc Gc wc) 0 (initState Pc : State VV.{u}) S8 := sr_step uu_pos m0 Pc_t0 (by decide +kernel) it1 sr0_1
theorem sr1_9 : ScaleRun Pc Gc (elig310 Pc Gc wc) 1 S17 S17 := sr_stop uu_pos m17 Pc_t1 (by decide +kernel)
theorem sr1_8 : ScaleRun Pc Gc (elig310 Pc Gc wc) 1 (S16 : State VV.{u}) S17 := sr_step uu_pos m16 Pc_t1 (by decide +kernel) it17 sr1_9
theorem sr1_7 : ScaleRun Pc Gc (elig310 Pc Gc wc) 1 (S15 : State VV.{u}) S17 := sr_step uu_pos m15 Pc_t1 (by decide +kernel) it16 sr1_8
theorem sr1_6 : ScaleRun Pc Gc (elig310 Pc Gc wc) 1 (S14 : State VV.{u}) S17 := sr_step uu_pos m14 Pc_t1 (by decide +kernel) it15 sr1_7
theorem sr1_5 : ScaleRun Pc Gc (elig310 Pc Gc wc) 1 (S13 : State VV.{u}) S17 := sr_step uu_pos m13 Pc_t1 (by decide +kernel) it14 sr1_6
theorem sr1_4 : ScaleRun Pc Gc (elig310 Pc Gc wc) 1 (S12 : State VV.{u}) S17 := sr_step uu_pos m12 Pc_t1 (by decide +kernel) it13 sr1_5
theorem sr1_3 : ScaleRun Pc Gc (elig310 Pc Gc wc) 1 (S11 : State VV.{u}) S17 := sr_step uu_pos m11 Pc_t1 (by decide +kernel) it12 sr1_4
theorem sr1_2 : ScaleRun Pc Gc (elig310 Pc Gc wc) 1 (S10 : State VV.{u}) S17 := sr_step uu_pos m10 Pc_t1 (by decide +kernel) it11 sr1_3
theorem sr1_1 : ScaleRun Pc Gc (elig310 Pc Gc wc) 1 (S9 : State VV.{u}) S17 := sr_step uu_pos m9 Pc_t1 (by decide +kernel) it10 sr1_2
theorem sr1_0 : ScaleRun Pc Gc (elig310 Pc Gc wc) 1 (SP1 : State VV.{u}) S17 := sr_step uu_pos mP1 Pc_t1 (by decide +kernel) it9 sr1_1
theorem sr2_9 : ScaleRun Pc Gc (elig310 Pc Gc wc) 2 S26 S26 := sr_stop uu_pos m26 Pc_t2 (by decide +kernel)
theorem sr2_8 : ScaleRun Pc Gc (elig310 Pc Gc wc) 2 (S25 : State VV.{u}) S26 := sr_step uu_pos m25 Pc_t2 (by decide +kernel) it26 sr2_9
theorem sr2_7 : ScaleRun Pc Gc (elig310 Pc Gc wc) 2 (S24 : State VV.{u}) S26 := sr_step uu_pos m24 Pc_t2 (by decide +kernel) it25 sr2_8
theorem sr2_6 : ScaleRun Pc Gc (elig310 Pc Gc wc) 2 (S23 : State VV.{u}) S26 := sr_step uu_pos m23 Pc_t2 (by decide +kernel) it24 sr2_7
theorem sr2_5 : ScaleRun Pc Gc (elig310 Pc Gc wc) 2 (S22 : State VV.{u}) S26 := sr_step uu_pos m22 Pc_t2 (by decide +kernel) it23 sr2_6
theorem sr2_4 : ScaleRun Pc Gc (elig310 Pc Gc wc) 2 (S21 : State VV.{u}) S26 := sr_step uu_pos m21 Pc_t2 (by decide +kernel) it22 sr2_5
theorem sr2_3 : ScaleRun Pc Gc (elig310 Pc Gc wc) 2 (S20 : State VV.{u}) S26 := sr_step uu_pos m20 Pc_t2 (by decide +kernel) it21 sr2_4
theorem sr2_2 : ScaleRun Pc Gc (elig310 Pc Gc wc) 2 (S19 : State VV.{u}) S26 := sr_step uu_pos m19 Pc_t2 (by decide +kernel) it20 sr2_3
theorem sr2_1 : ScaleRun Pc Gc (elig310 Pc Gc wc) 2 (S18 : State VV.{u}) S26 := sr_step uu_pos m18 Pc_t2 (by decide +kernel) it19 sr2_2
theorem sr2_0 : ScaleRun Pc Gc (elig310 Pc Gc wc) 2 (SP2 : State VV.{u}) S26 := sr_step uu_pos mP2 Pc_t2 (by decide +kernel) it18 sr2_1
theorem sr3_16 : ScaleRun Pc Gc (elig310 Pc Gc wc) 3 (S42 : State VV.{u}) (S42 : State VV.{u}) := sr_stop uu_pos m42 Pc_t3 (by decide +kernel)
theorem sr3_15 : ScaleRun Pc Gc (elig310 Pc Gc wc) 3 (S41 : State VV.{u}) (S42 : State VV.{u}) := sr_step uu_pos m41 Pc_t3 (by decide +kernel) it42 sr3_16
theorem sr3_14 : ScaleRun Pc Gc (elig310 Pc Gc wc) 3 (S40 : State VV.{u}) (S42 : State VV.{u}) := sr_step uu_pos m40 Pc_t3 (by decide +kernel) it41 sr3_15
theorem sr3_13 : ScaleRun Pc Gc (elig310 Pc Gc wc) 3 (S39 : State VV.{u}) (S42 : State VV.{u}) := sr_step uu_pos m39 Pc_t3 (by decide +kernel) it40 sr3_14
theorem sr3_12 : ScaleRun Pc Gc (elig310 Pc Gc wc) 3 (S38 : State VV.{u}) (S42 : State VV.{u}) := sr_step uu_pos m38 Pc_t3 (by decide +kernel) it39 sr3_13
theorem sr3_11 : ScaleRun Pc Gc (elig310 Pc Gc wc) 3 (S37 : State VV.{u}) (S42 : State VV.{u}) := sr_step uu_pos m37 Pc_t3 (by decide +kernel) it38 sr3_12
theorem sr3_10 : ScaleRun Pc Gc (elig310 Pc Gc wc) 3 (S36 : State VV.{u}) (S42 : State VV.{u}) := sr_step uu_pos m36 Pc_t3 (by decide +kernel) it37 sr3_11
theorem sr3_9 : ScaleRun Pc Gc (elig310 Pc Gc wc) 3 (S35 : State VV.{u}) (S42 : State VV.{u}) := sr_step uu_pos m35 Pc_t3 (by decide +kernel) it36 sr3_10
theorem sr3_8 : ScaleRun Pc Gc (elig310 Pc Gc wc) 3 (S34 : State VV.{u}) (S42 : State VV.{u}) := sr_step uu_pos m34 Pc_t3 (by decide +kernel) it35 sr3_9
theorem sr3_7 : ScaleRun Pc Gc (elig310 Pc Gc wc) 3 (S33 : State VV.{u}) (S42 : State VV.{u}) := sr_step uu_pos m33 Pc_t3 (by decide +kernel) it34 sr3_8
theorem sr3_6 : ScaleRun Pc Gc (elig310 Pc Gc wc) 3 (S32 : State VV.{u}) (S42 : State VV.{u}) := sr_step uu_pos m32 Pc_t3 (by decide +kernel) it33 sr3_7
theorem sr3_5 : ScaleRun Pc Gc (elig310 Pc Gc wc) 3 (S31 : State VV.{u}) (S42 : State VV.{u}) := sr_step uu_pos m31 Pc_t3 (by decide +kernel) it32 sr3_6
theorem sr3_4 : ScaleRun Pc Gc (elig310 Pc Gc wc) 3 (S30 : State VV.{u}) (S42 : State VV.{u}) := sr_step uu_pos m30 Pc_t3 (by decide +kernel) it31 sr3_5
theorem sr3_3 : ScaleRun Pc Gc (elig310 Pc Gc wc) 3 (S29 : State VV.{u}) (S42 : State VV.{u}) := sr_step uu_pos m29 Pc_t3 (by decide +kernel) it30 sr3_4
theorem sr3_2 : ScaleRun Pc Gc (elig310 Pc Gc wc) 3 (S28 : State VV.{u}) (S42 : State VV.{u}) := sr_step uu_pos m28 Pc_t3 (by decide +kernel) it29 sr3_3
theorem sr3_1 : ScaleRun Pc Gc (elig310 Pc Gc wc) 3 (S27 : State VV.{u}) (S42 : State VV.{u}) := sr_step uu_pos m27 Pc_t3 (by decide +kernel) it28 sr3_2
theorem sr3_0 : ScaleRun Pc Gc (elig310 Pc Gc wc) 3 (SP3 : State VV.{u}) (S42 : State VV.{u}) := sr_step uu_pos mP3 Pc_t3 (by decide +kernel) it27 sr3_1
theorem rf3 : RunFrom Pc Gc (elig310 Pc Gc wc) 3 (SP3 : State VV.{u}) (S42 : State VV.{u}).M := RunFrom.last _ _ sr3_0
theorem rf2 : RunFrom Pc Gc (elig310 Pc Gc wc) 2 (SP2 : State VV.{u}) (S42 : State VV.{u}).M := RunFrom.next 2 _ S26 _ (by decide) sr2_0 rf3
theorem rf1 : RunFrom Pc Gc (elig310 Pc Gc wc) 1 (SP1 : State VV.{u}) (S42 : State VV.{u}).M := RunFrom.next 1 _ S17 _ (by decide) sr1_0 rf2
theorem rf0 : RunFrom Pc Gc (elig310 Pc Gc wc) 0 (initState Pc : State VV.{u}) (S42 : State VV.{u}).M := RunFrom.next 0 _ S8 _ (by decide) sr0_0 rf1
theorem returns_final : Returns Pc Gc (elig310 Pc Gc wc) (S42 : State VV.{u}).M := rf0
theorem final_M : (S42 : State VV.{u}).M = T42.M := rfl

end ApproxMWM.Scaling.CE

namespace ApproxMWM.Scaling.CE
open Finset
universe u

theorem hw_c : ∀ e ∈ (Gc : SimpleGraph VV.{u}).edgeSet, 1 ≤ wc e ∧ wc e ≤ 2 ^ Pc.L := by
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet] at he
    change 0 < wt a.down b.down at he
    show 1 ≤ wt a.down b.down ∧ wt a.down b.down ≤ 2 ^ 3
    revert he; generalize a.down = x; generalize b.down = y; revert x y; decide

theorem heps_c : Pc.eps' ≤ (7 / 16 : ℝ) / 7 := by
  unfold Params.eps' Pc; norm_num

def Mopt : Finset (Sym2 VV.{u}) := {s(vx 0, vx 1), s(vx 3, vx 4), s(vx 2, vx 5)}

theorem Mopt_matching : IsMatching (Gc : SimpleGraph VV.{u}) Mopt := by
  unfold IsMatching
  refine ⟨?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem Mopt_sum : (∑ e ∈ (Mopt : Finset (Sym2 VV.{u})), wc e) = 13 := by decide +kernel

theorem Mfin_sum : (∑ e ∈ (T42 : Tab VV.{u}).M, wc e) = 7 := by decide +kernel

theorem not_approx (M : Finset (Sym2 VV.{u})) (hM : M = T42.M)
    (h : IsApproxMWM (Gc : SimpleGraph VV.{u}) (fun e => (wc e : ℝ)) (1 - 7 / 16) M) : False := by
  have h2 := h.2 Mopt Mopt_matching
  unfold weight at h2
  rw [hM] at h2
  have e1 : (∑ e ∈ (Mopt : Finset (Sym2 VV.{u})), (wc e : ℝ)) = 13 := by
    rw [← Nat.cast_sum, Mopt_sum]; norm_num
  have e2 : (∑ e ∈ (T42 : Tab VV.{u}).M, (wc e : ℝ)) = 7 := by
    rw [← Nat.cast_sum, Mfin_sum]; norm_num
  rw [e1, e2] at h2
  norm_num at h2

end ApproxMWM.Scaling.CE

open ApproxMWM.Scaling in
theorem solution : ¬ (∀ {V : Type} [Fintype V] [DecidableEq V] (P : Params) (G : SimpleGraph V)
    (w : Sym2 V → ℕ), (∀ e ∈ G.edgeSet, 1 ≤ w e ∧ w e ≤ 2 ^ P.L) → ∀ (ε : ℝ), P.eps' ≤ ε / 7 →
    (∃ M : Finset (Sym2 V), Returns P G (elig310 P G w) M) ∧
    ∀ M : Finset (Sym2 V), Returns P G (elig310 P G w) M →
      IsApproxMWM G (fun e => (w e : ℝ)) (1 - ε) M) := by
  intro H
  exact ApproxMWM.Scaling.CE.not_approx _ ApproxMWM.Scaling.CE.final_M
    ((H ApproxMWM.Scaling.CE.Pc ApproxMWM.Scaling.CE.Gc ApproxMWM.Scaling.CE.wc
      ApproxMWM.Scaling.CE.hw_c (7 / 16) ApproxMWM.Scaling.CE.heps_c).2 _
      ApproxMWM.Scaling.CE.returns_final)
