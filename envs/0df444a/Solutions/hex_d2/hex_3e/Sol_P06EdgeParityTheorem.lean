-- Prove2me | solution 1 for P06EdgeParityTheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-12T19:27:00.481051+00:00
-- url     : https://prove2.me/submissions/35572aa7-1a04-4902-af7b-86ee1caa1746

import Definitions.hex_ba.hex_5c.Def_P06EdgeParity
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Basic

namespace P06EdgeParity

variable {V : Type} {steps : List (Step V)}

/-- A labelled walk has a path of exactly the same length in the parity double
cover.  The endpoint layer is the starting layer xor the walk's accumulated
edge label. -/
theorem walk_lifts {u v : V} {b : Bool} {n : Nat}
    (h : Walk steps u v b n) (p : Bool) :
    LiftedWalk steps u p v (Bool.xor p b) n := by
  induction h generalizing p with
  | nil u => cases p <;> exact LiftedWalk.nil u _
  | @cons u v w b n s reverse hm hs ht tail ih =>
      have htail := ih (Bool.xor p s.label)
      have parity : Bool.xor (Bool.xor p s.label) b =
          Bool.xor p (Bool.xor s.label b) := by
        cases p <;> cases s.label <;> cases b <;> rfl
      rw [parity] at htail
      exact LiftedWalk.cons s reverse hm hs ht htail

/-- Conversely, projection of a lifted path is a labelled walk whose parity is
the xor of its endpoint layers.  This is the exact reachability equivalence
used by shortest-distance searches in the double cover. -/
theorem lifted_projects {u v : V} {p q : Bool} {n : Nat}
    (h : LiftedWalk steps u p v q n) :
    ∃ b : Bool, Walk steps u v b n ∧ q = Bool.xor p b := by
  induction h with
  | nil u p => exact ⟨false, Walk.nil u, by cases p <;> rfl⟩
  | @cons u v w p q n s reverse hm hs ht tail ih =>
      obtain ⟨b, hw, hq⟩ := ih
      refine ⟨Bool.xor s.label b, Walk.cons s reverse hm hs ht hw, ?_⟩
      rw [hq]
      cases p <;> cases s.label <;> cases b <;> rfl

/-- At every length and for either desired label parity, labelled-walk
reachability is identical to reachability in the parity double cover. -/
theorem walk_parity_iff_lifted {u v : V} {b : Bool} {n : Nat} (p : Bool) :
    Nonempty (Walk steps u v b n) ↔
    Nonempty (LiftedWalk steps u p v (Bool.xor p b) n) := by
  constructor
  · rintro ⟨h⟩
    exact ⟨walk_lifts h p⟩
  · rintro ⟨h⟩
    obtain ⟨b', hw, hq⟩ := lifted_projects h
    have hb : b' = b := by
      cases p <;> cases b <;> cases b' <;> simp_all [Bool.xor]
    subst b'
    exact ⟨hw⟩

def xorFold {α : Type} (f : α → Bool) (xs : List α) : Bool :=
  xs.foldr (fun x acc => Bool.xor (f x) acc) false

theorem xorFold_true_has_member {α : Type} (f : α → Bool) (xs : List α)
    (h : xorFold f xs = true) :
    ∃ x, x ∈ xs ∧ f x = true := by
  induction xs with
  | nil => simp [xorFold] at h
  | cons a xs ih =>
      change Bool.xor (f a) (xorFold f xs) = true at h
      by_cases ha : f a = true
      · exact ⟨a, by simp, ha⟩
      · have ht : xorFold f xs = true := by simpa [ha] using h
        obtain ⟨x, hx, hfx⟩ := ih ht
        exact ⟨x, by simp [hx], hfx⟩

theorem xorFold_erase {α : Type} [DecidableEq α] (f : α → Bool)
    (xs : List α) (hnd : xs.Nodup) (x : α) (hmem : x ∈ xs) :
    xorFold f (xs.erase x) = Bool.xor (xorFold f xs) (f x) := by
  induction xs generalizing x with
  | nil => simp at hmem
  | cons a xs ih =>
      simp only [List.nodup_cons] at hnd
      by_cases heq : a = x
      · subst x
        simp only [List.erase_cons_head]
        change xorFold f xs =
          Bool.xor (Bool.xor (f a) (xorFold f xs)) (f a)
        cases f a <;> cases xorFold f xs <;> rfl
      · have hm : x ∈ xs := by
          rcases List.mem_cons.mp hmem with h | h
          · exact (heq h.symm).elim
          · exact h
        have ht := ih hnd.2 x hm
        have he : (a :: xs).erase x = a :: xs.erase x := by
          simp [List.erase_cons, heq]
        rw [he]
        change Bool.xor (f a) (xorFold f (xs.erase x)) =
          Bool.xor (Bool.xor (f a) (xorFold f xs)) (f x)
        rw [ht]
        cases f a <;> cases xorFold f xs <;> cases f x <;> rfl
theorem mem_of_mem_erase {α : Type} [DecidableEq α] (xs : List α)
    {x y : α} (h : y ∈ xs.erase x) : y ∈ xs := by
  induction xs generalizing x y with
  | nil => simp at h
  | cons a xs ih =>
      by_cases heq : a = x
      · subst x
        simp only [List.erase_cons_head] at h
        exact List.mem_cons_of_mem a h
      · have he : (a :: xs).erase x = a :: xs.erase x := by simp [heq]
        rw [he] at h
        rcases List.mem_cons.mp h with h | h
        · subst y
          simp
        · exact List.mem_cons_of_mem a (ih h)

theorem erase_preserves_nodup {α : Type} [DecidableEq α] (xs : List α)
    (hnd : xs.Nodup) (x : α) : (xs.erase x).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      simp only [List.nodup_cons] at hnd
      by_cases heq : a = x
      · subst x
        simpa using hnd.2
      · have ht := ih hnd.2
        have he : (a :: xs).erase x = a :: xs.erase x := by simp [heq]
        have ha : a ∉ xs.erase x := by
          intro hm
          exact hnd.1 (mem_of_mem_erase xs hm)
        rw [he]
        simp [ha, ht]

def eraseChain {V : Type} [DecidableEq V] (c : Chain V) (e : Step V)
    (hmem : e ∈ c.edges) : Chain V :=
  ⟨c.edges.erase e, erase_preserves_nodup c.edges c.nodup e⟩

theorem boundary_true_has_incident {V : Type} [DecidableEq V] (c : Chain V)
    (v : V) (h : boundaryAt c v = true) :
    ∃ e, e ∈ c.edges ∧ incidence e v = true :=
  xorFold_true_has_member (fun e => incidence e v) c.edges h

/-- An odd boundary at u provides an edge traversable from u to a distinct
neighbor. The direction flag lets one edge record represent either undirected
orientation. -/
theorem incidence_eq_traversal_endpoints {V : Type} [DecidableEq V]
    (e : Step V) (reverse : Bool) (u w x : V)
    (hstart : depart e reverse = u) (hend : arrive e reverse = w) :
    incidence e x = Bool.xor (decide (x = u)) (decide (x = w)) := by
  cases reverse with
  | false =>
      change e.src = u at hstart
      change e.dst = w at hend
      simp [incidence, hstart, hend, eq_comm, Bool.xor_comm]
  | true =>
      change e.dst = u at hstart
      change e.src = w at hend
      simp [incidence, hstart, hend, eq_comm, Bool.xor_comm]

theorem incident_edge_can_start_walk {V : Type} [DecidableEq V]
    (e : Step V) (u : V) (h : incidence e u = true) :
    ∃ w reverse, w ≠ u ∧ depart e reverse = u ∧ arrive e reverse = w := by
  by_cases hs : e.src = u
  · have ht : e.dst ≠ u := by
      intro ht
      have hv : incidence e u = false := by simp [incidence, hs, ht]
      rw [hv] at h
      cases h
    refine ⟨e.dst, false, ht, ?_, ?_⟩
    · simp [depart, hs]
    · rfl
  · have ht : e.dst = u := by
      by_cases hd : e.dst = u
      · exact hd
      · have hv : incidence e u = false := by simp [incidence, hs, hd]
        rw [hv] at h
        cases h
    refine ⟨e.src, true, ?_, ?_, ?_⟩
    · exact hs
    · simp [depart, ht]
    · simp [arrive, hs]

theorem boundaryAt_eraseChain {V : Type} [DecidableEq V] (c : Chain V)
    (e : Step V) (hmem : e ∈ c.edges) (v : V) :
    boundaryAt (eraseChain c e hmem) v =
      Bool.xor (boundaryAt c v) (incidence e v) := by
  exact xorFold_erase (fun a => incidence a v) c.edges c.nodup e hmem

def BoundaryPair {V : Type} [DecidableEq V] (c : Chain V) (u v : V) : Prop :=
  ∀ x, boundaryAt c x =
    Bool.xor (decide (x = u)) (decide (x = v))

def EvenChain {V : Type} [DecidableEq V] (c : Chain V) : Prop :=
  ∀ x, boundaryAt c x = false

theorem boundaryPair_eraseChain {V : Type} [DecidableEq V] (c : Chain V)
    (u v w : V) (e : Step V) (hmem : e ∈ c.edges)
    (hpair : BoundaryPair c u v)
    (reverse : Bool) (hstart : depart e reverse = u)
    (hend : arrive e reverse = w) :
    BoundaryPair (eraseChain c e hmem) w v := by
  intro x
  rw [boundaryAt_eraseChain, hpair x,
    incidence_eq_traversal_endpoints e reverse u w x hstart hend]
  cases decide (x = u) <;> cases decide (x = v) <;>
    cases decide (x = w) <;> rfl

theorem xor_right_true_of_unequal {b d r : Bool}
    (h : Bool.xor b r = d) (hne : b ≠ d) : r = true := by
  cases b <;> cases d <;> cases r <;> simp_all [Bool.xor]

theorem xor_rearrange {a b c d : Bool}
    (h : Bool.xor b c = Bool.xor a d) :
    a = Bool.xor (Bool.xor d b) c := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [Bool.xor]

theorem evenChain_erase_has_pair_boundary {V : Type} [DecidableEq V]
    (c : Chain V) (e : Step V) (hmem : e ∈ c.edges)
    (heven : EvenChain c) :
    BoundaryPair (eraseChain c e hmem) e.src e.dst := by
  intro x
  rw [boundaryAt_eraseChain, heven x]
  simp only [Bool.false_xor]
  exact incidence_eq_traversal_endpoints e false e.src e.dst x rfl rfl

theorem chainLabel_eraseChain_early {V : Type} [DecidableEq V] (c : Chain V)
    (e : Step V) (hmem : e ∈ c.edges) :
    chainLabel (eraseChain c e hmem) =
      Bool.xor (chainLabel c) e.label := by
  exact xorFold_erase Step.label c.edges c.nodup e hmem

/-- Extract a u-v walk from a finite chain with boundary {u,v}, leaving an
even subchain. The subchain is supported in the original chain, so its edges
are disjoint from those used by the extracted walk. -/
theorem extract_path_and_even_remainder {V : Type} [DecidableEq V]
    {steps : List (Step V)} :
    ∀ n, ∀ (c : Chain V) (u v : V),
      c.edges.length = n →
      (∀ e, e ∈ c.edges → e ∈ steps) →
      BoundaryPair c u v →
      ∃ (b : Bool) (k : Nat) (r : Chain V),
        Walk steps u v b k ∧ EvenChain r ∧
        (∀ e, e ∈ r.edges → e ∈ c.edges) ∧
        k + chainSize r = n ∧
        chainLabel c = Bool.xor b (chainLabel r) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro c u v hlen hsubset hpair
      by_cases huv : u = v
      · subst v
        refine ⟨false, 0, c, Walk.nil u, ?_, ?_, ?_, ?_⟩
        · intro x
          have hx := hpair x
          simpa [EvenChain, BoundaryPair, Bool.xor] using hx
        · exact fun e he => he
        · simpa [chainSize] using hlen
        · simp [chainLabel]
      · have hu : boundaryAt c u = true := by
          have hx := hpair u
          simpa [BoundaryPair, huv] using hx
        obtain ⟨e, he, hinc⟩ := boundary_true_has_incident c u hu
        obtain ⟨w, reverse, hwu, hstart, hend⟩ :=
          incident_edge_can_start_walk e u hinc
        let c' := eraseChain c e he
        have hlenErase : c'.edges.length + 1 = n := by
          rw [show c'.edges = c.edges.erase e by rfl,
            List.length_erase_of_mem he, hlen]
          have hpos : 0 < n := by
            rw [← hlen]
            exact List.length_pos_of_mem he
          omega
        have hsub' : ∀ a, a ∈ c'.edges → a ∈ steps := by
          intro a ha
          exact hsubset a (mem_of_mem_erase c.edges ha)
        have hpair' : BoundaryPair c' w v :=
          boundaryPair_eraseChain c u v w e he hpair reverse hstart hend
        obtain ⟨b, k, r, hwalk, heven, hrsub, hsize, hlabel⟩ :=
          ih c'.edges.length (by omega) c' w v rfl hsub' hpair'
        have hrest : ∀ a, a ∈ r.edges → a ∈ c.edges := by
          intro a ha
          exact mem_of_mem_erase c.edges (hrsub a ha)
        have hwalk' : Walk steps u v (Bool.xor e.label b) (k + 1) :=
          Walk.cons e reverse (hsubset e he) hstart hend hwalk
        refine ⟨Bool.xor e.label b, k + 1, r, hwalk', heven, hrest, ?_, ?_⟩
        · simp only [chainSize] at hsize ⊢
          omega
        · have hlabelErase := chainLabel_eraseChain_early c e he
          have hxor : Bool.xor b (chainLabel r) =
              Bool.xor (chainLabel c) e.label :=
            hlabel.symm.trans hlabelErase
          exact xor_rearrange hxor

theorem chainLabel_eraseChain {V : Type} [DecidableEq V] (c : Chain V)
    (e : Step V) (hmem : e ∈ c.edges) :
    chainLabel (eraseChain c e hmem) =
      Bool.xor (chainLabel c) e.label := by
  exact xorFold_erase Step.label c.edges c.nodup e hmem

/-- A nonzero-label even chain contains an odd closed walk. Removing one edge
leaves a chain with boundary at its endpoints; the preceding path extraction
closes that edge into a walk, unless the residual even chain already carries
the odd label. This ranges over every component, including a disconnected
odd circuit. -/
theorem evenChain_odd_label_has_closed_walk {V : Type} [DecidableEq V]
    {steps : List (Step V)} :
    ∀ n, ∀ (c : Chain V),
      chainSize c = n →
      (∀ e, e ∈ c.edges → e ∈ steps) →
      EvenChain c →
      chainLabel c = true →
      ∃ v k, Walk steps v v true k ∧ k ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro c hsize hsubset heven hlabel
      cases hlist : c.edges with
      | nil =>
          simp [chainLabel, hlist] at hlabel
      | cons e tail =>
          have he : e ∈ c.edges := by simp [hlist]
          let c' := eraseChain c e he
          have hlenErase : c'.edges.length + 1 = n := by
            have hn : c.edges.length = n := hsize
            have hpos : 0 < c.edges.length := List.length_pos_of_mem he
            rw [show c'.edges = c.edges.erase e by rfl,
              List.length_erase_of_mem he, ← hn]
            omega
          have hsub' : ∀ a, a ∈ c'.edges → a ∈ steps := by
            intro a ha
            exact hsubset a (mem_of_mem_erase c.edges ha)
          have hpair : BoundaryPair c' e.src e.dst :=
            evenChain_erase_has_pair_boundary c e he heven
          obtain ⟨b, k, r, hwalk, hrEven, hrsub, hrsize, hrlabel⟩ :=
            extract_path_and_even_remainder c'.edges.length c' e.src e.dst
              rfl hsub' hpair
          have htotal : Bool.xor b (chainLabel r) =
              Bool.xor true e.label :=
            hrlabel.symm.trans (by simpa [hlabel] using chainLabel_eraseChain_early c e he)

          by_cases hodd : Bool.xor e.label b = true
          · have hclosed : Walk steps e.dst e.dst true (k + 1) := by
              simpa [hodd, depart, arrive] using
                (Walk.cons e true (hsubset e he) rfl rfl hwalk)
            refine ⟨e.dst, k + 1, hclosed, ?_⟩
            have hlenPath : k + 1 ≤ n := by
              have hs := hrsize
              simp only [chainSize] at hs
              omega
            exact hlenPath
          · have hxorFalse : Bool.xor e.label b = false := by
              cases hx : Bool.xor e.label b <;> simp_all [hodd]
            have hrel : true = Bool.xor (Bool.xor e.label b) (chainLabel r) :=
              xor_rearrange htotal
            have hremOdd : chainLabel r = true := by
              rw [hxorFalse] at hrel
              simpa using hrel
            have hrlt : chainSize r < n := by
              have hs := hrsize
              simp only [chainSize] at hs
              omega
            have hsubR : ∀ a, a ∈ r.edges → a ∈ steps := by
              intro a ha
              exact hsubset a (mem_of_mem_erase c.edges (hrsub a ha))
            obtain ⟨v, m, hclosed, hbound⟩ :=
              ih (chainSize r) hrlt r rfl hsubR hrEven hremOdd
            exact ⟨v, m, hclosed, Nat.le_trans hbound (by omega)⟩

/-- Toggle an edge in a finite-support mod-two chain. -/
def toggleChain {V : Type} [DecidableEq V] (c : Chain V) (e : Step V) : Chain V :=
  if h : e ∈ c.edges then eraseChain c e h
  else ⟨e :: c.edges, by simp [h, c.nodup]⟩

theorem toggleChain_boundary {V : Type} [DecidableEq V] (c : Chain V)
    (e : Step V) (x : V) :
    boundaryAt (toggleChain c e) x =
      Bool.xor (boundaryAt c x) (incidence e x) := by
  by_cases hm : e ∈ c.edges
  · simpa [toggleChain, hm] using boundaryAt_eraseChain c e hm x
  · simp [toggleChain, hm, boundaryAt]
    cases boundaryAt c x <;> cases incidence e x <;> simp [Bool.xor]

theorem toggleChain_label {V : Type} [DecidableEq V] (c : Chain V)
    (e : Step V) :
    chainLabel (toggleChain c e) =
      Bool.xor (chainLabel c) e.label := by
  by_cases hm : e ∈ c.edges
  · simpa [toggleChain, hm] using chainLabel_eraseChain c e hm
  · simp [toggleChain, hm, chainLabel]
    cases chainLabel c <;> cases e.label <;> simp [Bool.xor]

theorem toggleChain_size_le {V : Type} [DecidableEq V] (c : Chain V)
    (e : Step V) : chainSize (toggleChain c e) ≤ chainSize c + 1 := by
  by_cases hm : e ∈ c.edges
  · have ht : toggleChain c e = eraseChain c e hm := by simp [toggleChain, hm]
    rw [ht]
    change (c.edges.erase e).length ≤ c.edges.length + 1
    rw [List.length_erase_of_mem hm]
    omega
  · simp [toggleChain, hm, chainSize]

theorem toggleChain_support {V : Type} [DecidableEq V] (c : Chain V)
    (e : Step V) :
    ∀ a, a ∈ (toggleChain c e).edges → a ∈ c.edges ∨ a = e := by
  intro a ha
  by_cases hm : e ∈ c.edges
  · have ht : (toggleChain c e).edges = (eraseChain c e hm).edges := by
      simp [toggleChain, hm]
    rw [ht] at ha
    exact Or.inl (mem_of_mem_erase c.edges ha)
  · have ht : (toggleChain c e).edges = e :: c.edges := by
      simp [toggleChain, hm]
    rw [ht] at ha
    rcases List.mem_cons.mp ha with heq | ha
    · exact Or.inr heq
    · exact Or.inl ha

/-- Toggling each traversal of a labelled walk modulo two produces a finite
chain with the same endpoint boundary and label parity. Repeated edge
occurrences cancel, so its support never exceeds the walk length. -/
theorem walk_to_mod2_chain {V : Type} [DecidableEq V]
    {steps : List (Step V)} {u v : V} {b : Bool} {n : Nat}
    (h : Walk steps u v b n) :
    ∃ c : Chain V, BoundaryPair c u v ∧ chainLabel c = b ∧
      chainSize c ≤ n ∧ ∀ e, e ∈ c.edges → e ∈ steps := by
  induction h with
  | nil u =>
      refine ⟨⟨[], by simp⟩, ?_, ?_, ?_, ?_⟩
      · intro x
        simp [BoundaryPair, boundaryAt]
      · simp [chainLabel]
      · simp [chainSize]
      · intro e he
        simp at he
  | @cons u v w p n s reverse hm hs ht tail ih =>
      obtain ⟨c, hpair, hlabel, hsize, hsub⟩ := ih
      let c' := toggleChain c s
      refine ⟨c', ?_, ?_, ?_, ?_⟩
      · intro x
        rw [toggleChain_boundary, hpair x,
          incidence_eq_traversal_endpoints s reverse u v x hs ht]
        cases decide (x = u) <;> cases decide (x = v) <;>
          cases decide (x = w) <;> rfl
      · rw [toggleChain_label, hlabel]
        cases p <;> cases s.label <;> rfl
      · have htoggle := toggleChain_size_le c s
        change chainSize (toggleChain c s) ≤ n + 1
        omega
      · intro e he
        obtain he' | he' := toggleChain_support c s e he
        · exact hsub e he'
        · subst e
          exact hm

theorem bool_xor_assoc (a b c : Bool) :
    Bool.xor (Bool.xor a b) c = Bool.xor a (Bool.xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

def toggleList {V : Type} [DecidableEq V] (c : Chain V) : List (Step V) → Chain V
  | [] => c
  | e :: es => toggleList (toggleChain c e) es

theorem toggleList_boundary {V : Type} [DecidableEq V] (c : Chain V)
    (es : List (Step V)) (x : V) :
    boundaryAt (toggleList c es) x =
      Bool.xor (boundaryAt c x) (xorFold (fun e => incidence e x) es) := by
  induction es generalizing c with
  | nil => simp [toggleList, xorFold, boundaryAt]
  | cons e es ih =>
      rw [toggleList, ih, toggleChain_boundary]
      simpa only [xorFold, List.foldr_cons] using
        bool_xor_assoc (boundaryAt c x) (incidence e x)
          (xorFold (fun e => incidence e x) es)

theorem toggleList_label {V : Type} [DecidableEq V] (c : Chain V)
    (es : List (Step V)) :
    chainLabel (toggleList c es) =
      Bool.xor (chainLabel c) (xorFold Step.label es) := by
  induction es generalizing c with
  | nil => simp [toggleList, xorFold, chainLabel]
  | cons e es ih =>
      rw [toggleList, ih, toggleChain_label]
      simpa only [xorFold, List.foldr_cons] using
        bool_xor_assoc (chainLabel c) e.label (xorFold Step.label es)

theorem toggleList_size_le {V : Type} [DecidableEq V] (c : Chain V)
    (es : List (Step V)) :
    chainSize (toggleList c es) ≤ chainSize c + es.length := by
  induction es generalizing c with
  | nil => simp [toggleList]
  | cons e es ih =>
      rw [toggleList]
      have ht := toggleChain_size_le c e
      have hi := ih (toggleChain c e)
      simp only [List.length_cons]
      omega

theorem toggleList_support {V : Type} [DecidableEq V] (c : Chain V)
    (es : List (Step V)) :
    ∀ a, a ∈ (toggleList c es).edges → a ∈ c.edges ∨ a ∈ es := by
  induction es generalizing c with
  | nil => intro a ha; exact Or.inl ha
  | cons e es ih =>
      intro a ha
      have hmem : a ∈ (toggleChain c e).edges ∨ a ∈ es :=
        ih (toggleChain c e) a ha
      rcases hmem with hmem | hmem
      · obtain hmem | rfl := toggleChain_support c e a hmem
        · exact Or.inl hmem
        · exact Or.inr (by simp)
      · exact Or.inr (by simp [hmem])

def xorChain {V : Type} [DecidableEq V] (c d : Chain V) : Chain V :=
  toggleList c d.edges

theorem xorChain_boundary {V : Type} [DecidableEq V] (c d : Chain V) (x : V) :
    boundaryAt (xorChain c d) x =
      Bool.xor (boundaryAt c x) (boundaryAt d x) := by
  exact toggleList_boundary c d.edges x

theorem xorChain_label {V : Type} [DecidableEq V] (c d : Chain V) :
    chainLabel (xorChain c d) =
      Bool.xor (chainLabel c) (chainLabel d) := by
  exact toggleList_label c d.edges

theorem xorChain_size_le {V : Type} [DecidableEq V] (c d : Chain V) :
    chainSize (xorChain c d) ≤ chainSize c + chainSize d := by
  exact toggleList_size_le c d.edges

theorem xorChain_support {V : Type} [DecidableEq V] (c d : Chain V) :
    ∀ e, e ∈ (xorChain c d).edges → e ∈ c.edges ∨ e ∈ d.edges :=
  toggleList_support c d.edges

private theorem lift0 {u v : V} {b : Bool} {n : ℕ} :
    Walk steps u v b n ↔ LiftedWalk steps u false v b n := by
  constructor
  · intro h;simpa using walk_lifts h false
  · intro h;obtain ⟨c,w,e⟩ := lifted_projects h;simp at e;exact e.symm ▸ w

private theorem search_iff {U : Type} [DecidableEq U] (E : List (Step U)) (u v : U) (δ : Bool) (n : ℕ) :
    (∃ c : Chain U, (∀ e∈c.edges,e∈E) ∧ BoundaryPair c u v ∧ chainLabel c=δ ∧ 1+chainSize c≤n) ↔
    ((∃ q, 1+q ≤ n ∧ LiftedWalk E u false v δ q) ∨
      (∃ d a z b, 1+d+a ≤ n ∧ LiftedWalk E u false v b d ∧ LiftedWalk E z false z true a)) := by
  constructor
  · rintro ⟨c,sub,pair,lab,sz⟩
    obtain ⟨b,k,r,w,even,subr,le,eq⟩ := extract_path_and_even_remainder (steps:=E) (chainSize c) c u v rfl sub pair
    by_cases h : b=δ
    · subst b;exact Or.inl ⟨k,by omega,lift0.mp w⟩
    · have odd : chainLabel r=true := by
        rw [lab] at eq
        cases a : chainLabel r <;> simp [a] at eq ⊢;exact (h eq.symm).elim
      obtain ⟨z,m,cl,bound⟩ := evenChain_odd_label_has_closed_walk (steps:=E) (chainSize r) r rfl
        (fun e he => sub e (subr e he)) even odd
      exact Or.inr ⟨k,m,z,b,by omega,lift0.mp w,lift0.mp cl⟩
  · rintro (⟨q,l,h⟩|⟨d,a,z,b,l,w,cl⟩)
    · obtain ⟨c,bp,lab,s,sub⟩ := walk_to_mod2_chain (lift0.mpr h)
      exact ⟨c,sub,bp,lab,by omega⟩
    obtain ⟨c,bp,lab,s,sub⟩ := walk_to_mod2_chain (lift0.mpr w)
    by_cases h : b=δ
    · exact ⟨c,sub,bp,lab.trans h,by omega⟩
    obtain ⟨r,ep,lr,sr,subr⟩ := walk_to_mod2_chain (lift0.mpr cl)
    refine ⟨xorChain c r,fun e he => (xorChain_support c r e he).elim (sub e) (subr e),?_,?_,?_⟩
    · intro x;rw [xorChain_boundary,bp x,ep x];simp
    · rw [xorChain_label,lab,lr];cases b <;> cases δ <;> simp_all
    · have := xorChain_size_le c r;omega

namespace Instance
variable {W : Type} [DecidableEq V] [DecidableEq W] (I : Instance V W)

omit [DecidableEq V] in
private theorem nodup_tag (x : W) (s : List ℕ) (h : s.Nodup) : (s.map (I.tag x)).Nodup :=
  h.map (fun _ _ e => congrArg Step.id e)

private theorem bnd (x : W) (s : List ℕ) (h : (s.map (I.tag x)).Nodup) (y : V) :
    boundaryAt ⟨s.map (I.tag x),h⟩ y = boundary I.H y s := by
  have e (i : ℕ) : incidence (I.tag x i) y = column I.H y i := by
    unfold incidence tag column
    simp only
    congr 1 <;> apply decide_eq_decide.mpr <;> exact eq_comm
  simp only [boundaryAt,boundary,List.foldr_map,e]

private theorem labels (x : W) (s : List ℕ) (h : (s.map (I.tag x)).Nodup) :
    chainLabel ⟨s.map (I.tag x),h⟩ = boundary I.G x s := by
  simp only [chainLabel,boundary,List.foldr_map,tag]

private theorem cancel (a b : Bool) : Bool.xor a b=false ↔ b=a := by cases a <;> cases b <;> decide
private theorem differ (a b : Bool) : Bool.xor a b=true ↔ b=(!a) := by cases a <;> cases b <;> decide

private theorem marked (n : ℕ) : I.KernelBy n ↔ I.SearchBy n := by
  constructor
  · rintro ⟨s,nd,sub,sz,even,x,odd⟩
    refine ⟨x,(search_iff _ _ _ _ _).mp ?_⟩
    refine ⟨⟨s.map (I.tag x),nodup_tag I x s nd⟩,?_,?_,?_,by simpa [chainSize] using sz⟩
    · intro e he
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
      exact List.mem_map.mpr ⟨i,sub i hi,rfl⟩
    · intro y
      rw [bnd]
      exact (cancel (column I.H y I.mark) (boundary I.H y s)).mp (even y)
    · rw [labels]
      exact (differ (column I.G x I.mark) (boundary I.G x s)).mp odd
  · rintro ⟨x,search⟩
    obtain ⟨⟨es,nd⟩,sub,pair,lab,sz⟩ := (search_iff (I.steps x) (I.H I.mark).1 (I.H I.mark).2 (I.delta x) n).mpr search
    have src (e : Step V) (he : e∈es) : e.id ∈ I.rest ∧ I.tag x e.id=e := by
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (sub e he)
      exact ⟨hi,rfl⟩
    let s := es.map Step.id
    have re : s.map (I.tag x) = es := by
      rw [show s=es.map Step.id from rfl,List.map_map]
      exact List.map_congr_left (f:=I.tag x ∘ Step.id) (g:=id) (fun e he => (src e he).2) |>.trans (List.map_id _)
    have hn : (s.map (I.tag x)).Nodup := by rwa [re]
    have ce : (⟨s.map (I.tag x),hn⟩ : Chain V)=⟨es,nd⟩ := by simp [re]
    refine ⟨s,hn.of_map _,?_,by simpa [s,chainSize] using sz,?_,x,?_⟩
    · intro i hi;obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi;exact (src e he).1
    · intro y
      apply (cancel (column I.H y I.mark) (boundary I.H y s)).mpr
      rw [← bnd I x s hn,ce];exact pair y
    · apply (differ (column I.G x I.mark) (boundary I.G x s)).mpr
      rw [← labels I x s hn,ce];exact lab
end Instance
end P06EdgeParity
open P06EdgeParity

theorem solution : ∀ (V W : Type) [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] (I : P06EdgeParity.Instance V W), I.Exact := by
  intro V W _ _ _ _ I
  have h := Instance.marked I
  exact ⟨h,congrArg Instance.minimum (funext (fun n => propext (h n)))⟩
