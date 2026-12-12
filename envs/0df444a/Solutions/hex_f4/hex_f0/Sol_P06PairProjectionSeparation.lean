-- Prove2me | solution 1 for P06PairProjectionSeparation
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-12T05:34:30.727044+00:00
-- url     : https://prove2.me/submissions/d67bba04-1ccc-46ca-bddb-03ebb7fa95ed

import Definitions.hex_50.hex_74.Def_P06PairProjection
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators

namespace P06PairProjection
variable {k : Nat} {a b : Fin k → Bool} {R : Type} [CommRing R]

def signal (a b : Fin k → Bool) : Tree k → Bool
  | .leaf i => a i && b i
  | .node l r => signal a b l || signal a b r

theorem selected (t : Tree k) (x : Tree k → Bool) (h : downward a b x t) (hx : x t = true) :
    pairProjection k a b := by
  induction t with
  | leaf i => exact ⟨i,h hx⟩
  | node l r hl hr =>
    rcases h.2.2 hx with hu|hu
    · exact hl h.1 hu
    · exact hr h.2.1 hu

theorem existence (t : Tree k) (cover : ∀ i, i ∈ leaves t) (a b : Fin k → Bool) :
    projects t a b ↔ pairProjection k a b := by
  constructor
  · rintro ⟨x,hx,h⟩; exact selected t x h hx
  · rintro ⟨i,ha,hb⟩
    refine ⟨signal a b,?_,?_⟩
    · have go (u : Tree k) (h : i ∈ leaves u) : signal a b u = true := by
        induction u with
        | leaf j => simp [leaves] at h; subst j; simp [signal,ha,hb]
        | node l r hl hr =>
          rw [leaves,List.mem_append] at h
          rcases h with h|h
          · simp [signal,hl h]
          · simp [signal,hr h]
      exact go _ (cover i)
    · clear cover
      induction t with
      | leaf j => simp [downward,signal]
      | node l r hl hr => simp [downward,signal,hl,hr]

theorem common_zero (c : Clause k) (a b u v : Fin k → Bool)
    (h : ¬clauseValue a b c) (h' : ¬clauseValue u v c) :
    ¬clauseValue (fun i => a i || u i) (fun i => b i || v i) c := by
  rintro ⟨⟨⟨i,w⟩,sg⟩,hx,he⟩
  have h₁ : literalValue a b ((i,w),sg) ≠ true := fun t => h ⟨_,hx,t⟩
  have h₂ : literalValue u v ((i,w),sg) ≠ true := fun t => h' ⟨_,hx,t⟩
  cases w <;> cases sg <;> simp [literalValue] at h₁ h₂ he <;> simp_all

theorem projection_lower (t : Tree k) (cover : ∀ i, i ∈ leaves t) : VisibleBound t := by
  classical
  intro m F eq
  have reject (v : Fin k → Bool) : ∃ j, ¬clauseValue v (fun i => !v i) (F j) := by
    apply Classical.byContradiction
    intro hn
    have h : cnfValue F v (fun i => !v i) := fun i => Classical.byContradiction fun hh => hn ⟨i,hh⟩
    obtain ⟨i,hv,hw⟩ := (existence t cover _ _).mp ((eq _ _).mp h)
    simp [hv] at hw
  choose f hf using reject
  have inj : Function.Injective f := by
    intro v w he
    have h₁ := hf v
    rw [he] at h₁
    have hz := common_zero _ _ _ _ _ h₁ (hf w)
    funext i
    by_cases h : v i = w i
    · exact h
    · exfalso
      apply hz
      apply (eq _ _).mpr
      apply (existence t cover _ _).mpr
      refine ⟨i,?_⟩
      cases e : v i <;> cases d : w i <;> simp_all
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f inj

def witness : Tree k → Expr k
  | .leaf i => .add (.add (.y (.a i)) (.mul (.a i) (.y (.b i))))
      (.mul (.x (.leaf i)) (.y (.forbid i)))
  | .node l r => .add (.add (.y (.down l r)) (.mul (.x (.node l r)) (witness l)))
      (.mul (.mul (.x (.node l r)) (.add .one (.x l))) (witness r))

theorem local_cost (t : Tree k) : uses (witness t) = slots t ∧
    degree true (witness t) ≤ 1 ∧ degree false (witness t) ≤ 2*t.height+2 ∧
    gates (witness t)+6 ≤ 10*t.leafCount := by
  induction t with
  | leaf i => simp [witness,uses,slots,gates,degree,ORTree.leafCount,ORTree.height]
  | node l r hl hr =>
    simp only [witness,uses,slots,List.nil_append,List.cons_append,hl.1,hr.1,degree,
      ORTree.height,gates,ORTree.leafCount,Bool.false_eq_true,↓reduceIte]
    exact ⟨trivial,by omega,by omega,by omega⟩

theorem ordinary (t : Tree k) (h : (2:R) = 0) (e : Env k R) :
    ev e (fun _ => 0) (witness t) = 0 ∧ ev e (violation e) (witness t) = e.x t := by
  induction t with
  | leaf i =>
    constructor
    · simp [witness,ev]
    · let x := e.x (.leaf i)
      change x*(1+e.a i)+ e.a i*(x*(1+e.b i)) + x*(e.a i*e.b i) = x
      calc
        _ = x + 2*(x*e.a i+x*e.a i*e.b i) := by ring
        _ = _ := by rw [h,zero_mul,add_zero]
  | node l r hl hr =>
    constructor
    · simp [witness,ev,hl.1,hr.1]
    · simp only [witness,ev,violation,hl.2,hr.2]
      let x := e.x (.node l r)
      calc
        _ = x + 2*(x*e.x l+x*(1+e.x l)*e.x r) := by unfold x; ring
        _ = _ := by rw [h,zero_mul,add_zero]

theorem short (t : Tree k) : Short t := by
  obtain ⟨hu,h₁,h₂,h₃⟩ := local_cost t
  refine ⟨.add (witness t) (.y (.root t)),?_,?_,?_,?_,?_⟩
  · simp [uses,hu]
  · simp [degree,h₁]
  · simp only [degree]; omega
  · simp only [gates]; omega
  · intro S _ h e
    obtain ⟨hz,hs⟩ := ordinary t h e
    constructor
    · simp [ev,hz]
    · simp only [ev,hs,violation]
      rw [add_comm 1,← add_assoc,← two_mul,h,zero_mul,zero_add]

end P06PairProjection

theorem solution : ∀ (k : Nat) (t : P06PairProjection.Tree k),
    (∀ i, i ∈ P06PairProjection.leaves t) →
    (∀ a b, P06PairProjection.projects t a b ↔ P06PairProjection.pairProjection k a b) ∧
    P06PairProjection.VisibleBound t ∧ P06PairProjection.Short t := by
  intro k t h
  exact ⟨P06PairProjection.existence t h,P06PairProjection.projection_lower t h,P06PairProjection.short t⟩
