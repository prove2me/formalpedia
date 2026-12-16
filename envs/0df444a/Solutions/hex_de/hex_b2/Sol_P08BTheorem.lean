-- Prove2me | solution 1 for P08BTheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-16T00:10:15.361478+00:00
-- url     : https://prove2.me/submissions/298f33a4-9d54-4731-afc7-7d1275b33037

import Definitions.hex_f6.hex_61.Def_P08BResult
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
set_option Elab.async false
set_option maxHeartbeats 600000
namespace Guarded
open Finset
variable {n s : ℕ} {D : Dag n s} {A B C : DB n s} {k m : ℕ}
private def free (p : Path n) (v : Info n) := ∀ i b, (i,b) ∈ demands v → p i = none
private def sat (x : Input n) (v : Info n) := v ≠ .low ∧ ∀ i b, (i,b) ∈ demands v → x i=b
private theorem freeSteps (p : Path n) (u v : Info n) (a : free p u) (b : free p v) :
    free p (joinAnd u v) ∧ free p (joinOr u v) := by
  have merge (S T : Bits n) (h : free p (.live S)) (r : free p (.live T)) : free p (.live (S ∪ T)) := by
    intro i b e;exact (mem_union.mp e).elim (h i b) (r i b)
  have high : free p .high := by simp [free,demands]
  have low : free p .low := by simp [free,demands]
  cases u <;> cases v <;> simp only [joinAnd,joinOr] <;> constructor <;> first | assumption | exact merge _ _ a b
private theorem freeAll (D : Dag n s) (p : Path n) : ∀ t j, free p (propagate D p t j) := by
  intro t;induction t with
  | zero => simp [propagate,free,demands]
  | succ t ih =>
    intro j;rw [propagate];cases D.op j with
    | con b => cases b <;> simp [free,demands]
    | lit i b =>
      cases z : p i with
      | none => simp [free,demands,z]
      | some c => by_cases h : c=b <;> simp [free,demands,z,h]
    | both a b => exact (freeSteps p _ _ (ih a) (ih b)).1
    | either a b => exact (freeSteps p _ _ (ih a) (ih b)).2
private theorem satSteps (x : Input n) (u v : Info n) :
    (sat x (joinAnd u v) → sat x u ∧ sat x v) ∧ (sat x (joinOr u v) → sat x u ∨ sat x v) := by
  have high : sat x .high := by simp [sat,demands]
  have low : ¬sat x .low := by simp [sat]
  have merge (S T : Bits n) (h : sat x (.live (S ∪ T))) : sat x (.live S) ∧ sat x (.live T) :=
    ⟨⟨by simp,fun i b e => h.2 i b (mem_union.mpr (.inl e))⟩,
     ⟨by simp,fun i b e => h.2 i b (mem_union.mpr (.inr e))⟩⟩
  cases u <;> cases v <;> simp [joinAnd,joinOr,high,low]
  exact ⟨merge _ _,fun e => .inl (merge _ _ e).1⟩
private theorem realizes (D : Dag n s) (p : Path n) (x : Input n)
    (e : ∀ i b, p i = some b → x i=b) : ∀ t j, sat x (propagate D p t j) → eval D x t j=true := by
  intro t;induction t with
  | zero => simp [propagate,sat]
  | succ t ih =>
    intro j;rw [propagate,eval];cases D.op j with
    | con b => cases b <;> simp [sat]
    | lit i b =>
      cases z : p i with
      | none => intro h;exact decide_eq_true (h.2 i b (by simp [demands,z]))
      | some c => by_cases h : c=b <;> simp [h,sat,z,e i c z]
    | both a b =>
      intro h;obtain ⟨l,r⟩ := (satSteps x _ _).1 h
      exact Bool.and_eq_true_iff.mpr ⟨ih _ l,ih _ r⟩
    | either a b =>
      intro h;exact Bool.or_eq_true_iff.mpr (((satSteps x _ _).2 h).imp (ih _) (ih _))
private theorem succeeds (p : Path n) (u : unate (result D p)) (h : result D p ≠ .low) :
    eval D (maximize p (result D p)) s D.root=true := by
  apply realizes D p _ (fun i b e => by simp [maximize,e])
  refine ⟨h,?_⟩
  intro i b e;have z := freeAll D p s D.root i b e
  cases b
  · have no : (i,true) ∉ demands (result D p) := fun v => u i v e
    simp [maximize,z,no]
  · change (i,true) ∈ demands (result D p) at e;simp [maximize,z,e]

private theorem extendsDB (d : Proof A k B) : A ⊆ B := by
  induction d with
  | start => exact Set.Subset.rfl
  | add _ _ ih => exact ih.trans (Set.subset_insert ..)
private theorem chain (d : Proof A k B) (h : Proof B m C) : Proof A (k+m) C := by
  induction h with
  | start => exact d
  | add _ st ih => exact .add ih st
private def guard (s) (p : Path n) : Clause n s :=
  univ.filter (fun l => (match l.1 with
    | .inl i => decide (p i = some (!l.2))
    | .inr _ => false) = true)
private theorem guard_step (p : Path n) (i) (h : p i = none) (b) :
    guard s (Function.update p i (some b)) = insert (il i (!b)) (guard s p) := by
  ext ⟨j,z⟩;cases j with
  | inr => simp [guard,il]
  | inl v =>
    by_cases a : v=i
    · subst v;cases z <;> cases b <;> simp [guard,h,il]
    · simp [guard,a,il]
private def denied (p : Path n) (j : Fin s) := insert (gl j false) (guard s p)
private theorem andStep {p : Path n} {j a : Fin s}
    (gate : ({gl j false,gl a true} : Clause n s) ∈ B) (low : denied p a ∈ B) :
    Step B (denied p j) := by
  have z := Step.resolve (C:={gl j false}) (D:=guard s p) (.inr a)
    (show insert (gl a true) {gl j false} ∈ B by
      rw [show ({gl a true,gl j false} : Clause n s) = {gl j false,gl a true} by ext; simp [or_comm]]
      exact gate) low
  simpa [denied] using z
private theorem orSteps {p : Path n} {j a b : Fin s}
    (gate : ({gl j false,gl a true,gl b true} : Clause n s) ∈ B)
    (l : denied p a ∈ B) (r : denied p b ∈ B) : ∃ t ≤ 2, ∃ C, Proof B t C ∧ denied p j ∈ C := by
  let M := insert (gl b true) (denied p j)
  have st : Step B M := by
    have z := Step.resolve (C:={gl b true,gl j false}) (D:=guard s p) (.inr a)
      (show insert (gl a true) {gl b true,gl j false} ∈ B by
        rw [show ({gl a true,gl b true,gl j false} : Clause n s) = {gl j false,gl a true,gl b true} by
          ext; simp [or_assoc,or_comm,or_left_comm]]
        exact gate) l
    simpa [M,denied] using z
  have next : Step (insert M B) (denied p j) := by
    have z := Step.resolve (A:=insert M B) (C:=denied p j) (D:=guard s p) (.inr b)
      (Set.mem_insert _ _) (Set.mem_insert_of_mem _ r)
    simpa [denied] using z
  exact ⟨2,by decide,_,.add (.add .start st) next,Set.mem_insert _ _⟩
private theorem one {c : Clause n s} (h : Step B c) : ∃ t ≤ 2, ∃ C, Proof B t C ∧ c∈C :=
  ⟨1,by decide,_,.add .start h,Set.mem_insert _ _⟩
private theorem step (p : Path n) (db : cnf D ⊆ B) (t) (j : Fin s) (ht : j.val = t)
    (haveLow : ∀ i : Fin s, i.val < t → propagate D p t i = .low → denied p i ∈ B)
    (h : propagate D p (t+1) j = .low) : ∃ k ≤ 2, ∃ C, Proof B k C ∧ denied p j ∈ C := by
  have clause (c : Clause n s) (hc : c ∈ clauses j (D.op j)) : c ∈ B := db (Or.inr ⟨j,hc⟩)
  have top := D.top j;rw [propagate] at h
  cases op : D.op j with
  | con b =>
    rw [op] at h;cases b
    · exact one (.weaken (clause {gl j false} (by simp [op,clauses])) (by simp [denied]))
    · simp at h
  | lit i b =>
    rw [op] at h
    have z : p i=some (!b) := by cases e : p i <;> cases b <;> simp [e] at h ⊢ <;> grind
    apply one (.weaken (clause {gl j false,il i b} (by simp [op,clauses])) ?_)
    have mem : il i b ∈ guard s p := by simp [il,guard,z]
    simp [denied,mem]
  | both a b =>
    rw [op] at h top;obtain ⟨la,lb⟩ := top
    have lo : propagate D p t a = .low ∨ propagate D p t b = .low := by
      cases ea : propagate D p t a <;> cases eb : propagate D p t b <;> simp [ea,eb,joinAnd] at h ⊢
    rcases lo with l|r
    · exact one (andStep (clause {gl j false,gl a true} (by simp [op,clauses])) (haveLow a (by omega) l))
    · exact one (andStep (clause {gl j false,gl b true} (by simp [op,clauses])) (haveLow b (by omega) r))
  | either a b =>
    rw [op] at h top;obtain ⟨la,lb⟩ := top
    have lo : propagate D p t a = .low ∧ propagate D p t b = .low := by
      cases ea : propagate D p t a <;> cases eb : propagate D p t b <;> simp [ea,eb,joinOr] at h ⊢
    exact orSteps (clause {gl j false,gl a true,gl b true} (by simp [op,clauses]))
      (haveLow a (by omega) lo.1) (haveLow b (by omega) lo.2)

private theorem stable (D : Dag n s) (p : Path n) : ∀ t (j : Fin s), j.val<t →
    propagate D p (t+1) j = propagate D p t j := by
  intro t;induction t with
  | zero => intro j h;omega
  | succ t ih =>
    intro j h;have top := D.top j
    conv_lhs => rw [propagate]
    conv_rhs => rw [propagate]
    cases op : D.op j with
    | con | lit => rfl
    | both a b | either a b =>
      rw [op] at top;obtain ⟨la,lb⟩ := top
      simp only [ih a (by omega),ih b (by omega)]
private theorem bottom (p : Path n) (db : cnf D ⊆ A) : ∀ t, t ≤ s →
    ∃ k ≤ 2*t, ∃ B, Proof A k B ∧ ∀ i : Fin s, i.val<t → propagate D p t i = .low → denied p i ∈ B := by
  intro t;induction t with
  | zero => exact fun _ => ⟨0,le_rfl,A,.start,fun i h => (Nat.not_lt_zero _ h).elim⟩
  | succ t ih =>
    intro h;obtain ⟨k,b,B,d,u⟩ := ih (by omega)
    let j : Fin s := ⟨t,h⟩
    have old (i : Fin s) (hi : i.val<t) (e : propagate D p (t+1) i = .low) : denied p i ∈ B :=
      u i hi ((stable D p t i hi).symm.trans e)
    by_cases e : propagate D p (t+1) j = .low
    · obtain ⟨l,c,C,f,v⟩ := step p (db.trans (extendsDB d)) t j rfl u e
      refine ⟨_,by show k+l≤2*(t+1);omega,C,chain d f,?_⟩
      intro i hi q;by_cases eq : i.val=t
      · have a : i=j := Fin.ext eq;rw [a];exact v
      · exact extendsDB f (old _ (by omega) q)
    · refine ⟨k,by omega,B,d,?_⟩
      intro i hi q;by_cases eq : i.val=t
      · have a : i=j := Fin.ext eq;exact (e (a ▸ q)).elim
      · exact old i (by omega) q

private theorem tree (D : Dag n s) : ∀ T p, Valid D T p → ∀ A, cnf D ⊆ A →
    (∃ x ∈ candidates D T p, eval D x s D.root = true) ∨
    (∃ k ≤ size T * (2*s+1), ∃ B, Proof A k B ∧ guard s p ∈ B) := by
  intro T;induction T with
  | leaf =>
    intro p u A db
    by_cases h : result D p = .low
    · right;obtain ⟨k,b,B,d,f⟩ := bottom p db s le_rfl
      have z := Step.resolve (A:=B) (C:=∅) (D:=guard s p) (.inr D.root)
        (extendsDB d (db (Or.inl rfl))) (f _ D.root.isLt h)
      rw [empty_union] at z
      exact ⟨k+1,by simp [size,b],_,.add d z,Set.mem_insert _ _⟩
    · left;exact ⟨_,by simp [candidates],succeeds p u h⟩
  | test i l r ih jh =>
    intro p v A db;obtain ⟨e,v₁,v₂⟩ := (show p i = none ∧ _ ∧ _ from v)
    rcases ih _ v₁ A db with h|⟨k,b,B,d,lo⟩
    · left;obtain ⟨x,hx,w⟩ := h;exact ⟨x,List.mem_append.mpr (.inl hx),w⟩
    rcases jh _ v₂ B (db.trans (extendsDB d)) with h|⟨m,c,C,f,hi⟩
    · left;obtain ⟨x,hx,w⟩ := h;exact ⟨x,List.mem_append.mpr (.inr hx),w⟩
    right;rw [guard_step p i e] at lo hi
    have z := Step.resolve (A:=C) (C:=guard s p) (D:=guard s p) (.inl i) (extendsDB f lo) hi
    rw [union_idempotent] at z
    refine ⟨k+m+1,?_,_,.add (chain d f) z,Set.mem_insert _ _⟩
    rw [size,add_mul,add_mul,one_mul];omega
private theorem conclusion : Result := by
  intro n s D T val
  rcases tree D T _ val _ Set.Subset.rfl with h|⟨k,b,A,d,z⟩
  · exact .inl h
  · have e : guard s (fun _ : Fin n => none) = ∅ := by
      ext ⟨i,v⟩;cases i <;> simp [guard]
    rw [e] at z;exact .inr ⟨k,b,A,d,z⟩
end Guarded

theorem solution : Guarded.Result := by
  exact Guarded.conclusion
