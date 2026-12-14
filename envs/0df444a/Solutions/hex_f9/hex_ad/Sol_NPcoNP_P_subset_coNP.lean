-- Prove2me | solution 1 for NPcoNP.P_subset_coNP
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T18:06:24.992334+00:00
-- url     : https://prove2.me/submissions/9aad3eea-eb0e-4428-be1a-cf51a78173c6

import Mathlib
import Definitions.hex_c3.hex_fc.Def_FC_BitstringEncoding
import Definitions.hex_a9.hex_f0.Def_FC_Complexity
set_option autoImplicit false
open Turing TM2

def cpG {Λ : Type} : Option Λ → Option (Λ ⊕ Unit)
  | some l => some (Sum.inl l)
  | none => some (Sum.inr ())

def cpLift (tm : FinTM2) : TM2.Stmt tm.Γ tm.Λ tm.σ →
    TM2.Stmt tm.Γ (tm.Λ ⊕ Unit) (tm.σ × Option Bool)
  | .push k f q => .push k (fun s => f s.1) (cpLift tm q)
  | .peek k f q => .peek k (fun s o => (f s.1 o, s.2)) (cpLift tm q)
  | .pop k f q => .pop k (fun s o => (f s.1 o, s.2)) (cpLift tm q)
  | .load f q => .load (fun s => (f s.1, s.2)) (cpLift tm q)
  | .branch p q1 q2 => .branch (fun s => p s.1) (cpLift tm q1) (cpLift tm q2)
  | .goto f => .goto (fun s => Sum.inl (f s.1))
  | .halt => .goto (fun _ => Sum.inr ())

@[reducible] def cpMachine (tm : FinTM2) (e : tm.Γ tm.k₁ ≃ Bool) : FinTM2 where
  K := tm.K
  k₀ := tm.k₀
  k₁ := tm.k₁
  Γ := tm.Γ
  Λ := tm.Λ ⊕ Unit
  main := Sum.inl tm.main
  σ := tm.σ × Option Bool
  initialState := (tm.initialState, none)
  Γk₀Fin := tm.Γk₀Fin
  ΛFin := by haveI := tm.ΛFin; infer_instance
  σFin := by haveI := tm.σFin; infer_instance
  kFin := tm.kFin
  m := fun
    | Sum.inl l => cpLift tm (tm.m l)
    | Sum.inr _ =>
      .pop tm.k₁ (fun s o => (s.1, o.map e))
        (.push tm.k₁ (fun s => e.symm (!(s.2.getD false)))
          (.load (fun _ => (tm.initialState, none)) .halt))

theorem cpLift_stepAux (tm : FinTM2) (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (v : tm.σ) (o : Option Bool)
    (S : ∀ k, List (tm.Γ k)) :
    TM2.stepAux (cpLift tm q) (v, o) S =
      (⟨cpG (TM2.stepAux q v S).l, ((TM2.stepAux q v S).var, o), (TM2.stepAux q v S).stk⟩ :
        TM2.Cfg tm.Γ (tm.Λ ⊕ Unit) (tm.σ × Option Bool)) := by
  induction q generalizing v S with
  | push k f q ih => simp only [cpLift, TM2.stepAux]; exact ih _ _
  | peek k f q ih => simp only [cpLift, TM2.stepAux]; exact ih _ _
  | pop k f q ih => simp only [cpLift, TM2.stepAux]; exact ih _ _
  | load f q ih => simp only [cpLift, TM2.stepAux]; exact ih _ _
  | branch p q1 q2 ih1 ih2 =>
    simp only [cpLift, TM2.stepAux]
    cases p v <;> simp [ih1, ih2]
  | goto f => rfl
  | halt => rfl

def cpF (tm : FinTM2) (c : TM2.Cfg tm.Γ tm.Λ tm.σ) :
    TM2.Cfg tm.Γ (tm.Λ ⊕ Unit) (tm.σ × Option Bool) :=
  ⟨cpG c.l, (c.var, none), c.stk⟩

theorem cpIter (tm : FinTM2) (e : tm.Γ tm.k₁ ≃ Bool) (n : ℕ) :
    ∀ c c' : TM2.Cfg tm.Γ tm.Λ tm.σ,
    (flip Option.bind tm.step)^[n] (some c) = some c' →
    (flip Option.bind (cpMachine tm e).step)^[n] (some (cpF tm c)) = some (cpF tm c') := by
  induction n with
  | zero =>
    intro c c' h
    have : c = c' := Option.some.inj h
    subst this; rfl
  | succ n ih =>
    intro c c' h
    rw [Function.iterate_succ_apply'] at h ⊢
    cases h1 : (flip Option.bind tm.step)^[n] (some c) with
    | none =>
      rw [h1] at h
      have h2 : (none : Option (TM2.Cfg tm.Γ tm.Λ tm.σ)) = some c' := h
      cases h2
    | some c1 =>
      rw [h1] at h
      rw [ih c c1 h1]
      obtain ⟨l, v, S⟩ := c1
      cases l with
      | none =>
        have h2 : (none : Option (TM2.Cfg tm.Γ tm.Λ tm.σ)) = some c' := h
        cases h2
      | some l =>
        have h' : TM2.stepAux (tm.m l) v S = c' := by
          have : tm.step ⟨some l, v, S⟩ = some c' := h
          exact Option.some.inj this
        subst h'
        show some (TM2.stepAux (cpLift tm (tm.m l)) (v, none) S) = _
        rw [cpLift_stepAux]
        rfl

theorem cpFinal (tm : FinTM2) (e : tm.Γ tm.k₁ ≃ Bool) (x : tm.Γ tm.k₁) :
    (cpMachine tm e).step (cpF tm (haltList tm [x])) =
      some (haltList (cpMachine tm e) [e.symm (!(e x))]) := by
  show some (TM2.stepAux _ _ _) = _
  congr 1
  unfold haltList
  simp only [cpMachine, TM2.stepAux, cpF, haltList]
  congr 1
  funext k'
  by_cases h : k' = tm.k₁
  · subst h; simp
  · simp [Function.update_of_ne h, h]

theorem cpInit (tm : FinTM2) (e : tm.Γ tm.k₁ ≃ Bool) (s : List (tm.Γ tm.k₀)) :
    initList (cpMachine tm e) s = cpF tm (initList tm s) := rfl

open NPcoNP NPcoNP.BitstringEncoding in
theorem cpPoly (L : List Bool → Bool) (hL : IsPolyTime L) :
    IsPolyTime (fun x => !(L x)) := by
  obtain ⟨h⟩ := hL
  refine ⟨{ tm := cpMachine h.tm h.outputAlphabet
            inputAlphabet := h.inputAlphabet
            outputAlphabet := h.outputAlphabet
            time := h.time + Polynomial.C 1
            outputsFun := ?_ }⟩
  intro x
  obtain ⟨⟨k, hk⟩, hle⟩ := h.outputsFun x
  have hk0 : (flip Option.bind h.tm.step)^[k] (some (initList h.tm
      (List.map h.inputAlphabet.invFun (bitEncode x)))) =
      some (haltList h.tm [h.outputAlphabet.invFun (L x)]) := hk
  have hk1 := cpIter h.tm h.outputAlphabet k _ _ hk0
  refine ⟨⟨k + 1, ?_⟩, ?_⟩
  · show (flip Option.bind (cpMachine h.tm h.outputAlphabet).step)^[k + 1]
      (some (initList (cpMachine h.tm h.outputAlphabet)
        (List.map h.inputAlphabet.invFun (bitEncode x)))) =
      some (haltList (cpMachine h.tm h.outputAlphabet) [h.outputAlphabet.invFun (!(L x))])
    rw [Function.iterate_succ_apply', cpInit, hk1]
    have := cpFinal h.tm h.outputAlphabet (h.outputAlphabet.invFun (L x))
    simp only [Equiv.invFun_as_coe, Equiv.apply_symm_apply] at this ⊢
    exact this
  · have hle' : k ≤ Polynomial.eval (bitEncode x).length h.time := hle
    show k + 1 ≤ Polynomial.eval (bitEncode x).length (h.time + Polynomial.C 1)
    simp only [Polynomial.eval_add, Polynomial.eval_C]
    omega

@[reducible] def psnΓ (tm : FinTM2) : Option tm.K → Type
  | none => Bool
  | some k => tm.Γ k

def psnLift (tm : FinTM2) : TM2.Stmt tm.Γ tm.Λ tm.σ →
    TM2.Stmt (psnΓ tm) (tm.Λ ⊕ Fin 3) (tm.σ × Option Bool)
  | .push k f q => .push (some k) (fun s => f s.1) (psnLift tm q)
  | .peek k f q => .peek (some k) (fun s o => (f s.1 o, s.2)) (psnLift tm q)
  | .pop k f q => .pop (some k) (fun s o => (f s.1 o, s.2)) (psnLift tm q)
  | .load f q => .load (fun s => (f s.1, s.2)) (psnLift tm q)
  | .branch p q1 q2 => .branch (fun s => p s.1) (psnLift tm q1) (psnLift tm q2)
  | .goto f => .goto (fun s => Sum.inl (f s.1))
  | .halt => .halt

@[reducible] def psnMachine (tm : FinTM2) (e : tm.Γ tm.k₀ ≃ Bool) : FinTM2 where
  K := Option tm.K
  k₀ := some tm.k₀
  k₁ := some tm.k₁
  Γ := psnΓ tm
  Λ := tm.Λ ⊕ Fin 3
  main := Sum.inr 0
  σ := tm.σ × Option Bool
  initialState := (tm.initialState, none)
  Γk₀Fin := tm.Γk₀Fin
  ΛFin := by haveI := tm.ΛFin; infer_instance
  σFin := by haveI := tm.σFin; infer_instance
  kFin := by haveI := tm.kFin; infer_instance
  m := fun
    | Sum.inl l => psnLift tm (tm.m l)
    | Sum.inr 0 =>
      .pop (some tm.k₀) (fun s o => (s.1, o.map e))
        (.branch (fun s => s.2 == some true)
          (.pop (some tm.k₀) (fun s o => (s.1, o.map e))
            (.push (none : Option tm.K) (fun s => s.2.getD false) (.goto fun _ => Sum.inr 0)))
          (.goto fun _ => Sum.inr 1))
    | Sum.inr 1 =>
      .pop (some tm.k₀) (fun s o => (s.1, o.map e))
        (.branch (fun s => s.2.isSome) (.goto fun _ => Sum.inr 1) (.goto fun _ => Sum.inr 2))
    | Sum.inr 2 =>
      .pop (none : Option tm.K) (fun s o => (s.1, o))
        (.branch (fun s => s.2.isSome)
          (.push (some tm.k₀) (fun s => e.symm (s.2.getD false)) (.goto fun _ => Sum.inr 2))
          (.goto fun _ => Sum.inl tm.main))

def psnStk (tm : FinTM2) (S : ∀ k, List (tm.Γ k)) : ∀ k : Option tm.K, List (psnΓ tm k)
  | none => []
  | some k => S k

theorem psnStk_update (tm : FinTM2) (S : ∀ k, List (tm.Γ k)) (k : tm.K) (a : List (tm.Γ k)) :
    Function.update (psnStk tm S) (some k) a = psnStk tm (Function.update S k a) := by
  funext k'
  cases k' with
  | none => rfl
  | some k' =>
    by_cases h : k' = k
    · subst h
      rw [Function.update_self]
      simp [psnStk]
    · rw [Function.update_of_ne (by simpa using h)]
      simp [psnStk, Function.update_of_ne, h]

theorem psnLift_stepAux (tm : FinTM2) (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (v : tm.σ) (o : Option Bool)
    (S : ∀ k, List (tm.Γ k)) :
    TM2.stepAux (psnLift tm q) (v, o) (psnStk tm S) =
      (⟨(TM2.stepAux q v S).l.map Sum.inl, ((TM2.stepAux q v S).var, o),
        psnStk tm (TM2.stepAux q v S).stk⟩ : TM2.Cfg (psnΓ tm) (tm.Λ ⊕ Fin 3) (tm.σ × Option Bool)) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [psnLift, TM2.stepAux]
    convert ih v (Function.update S k (f v :: S k)) using 2
    exact psnStk_update tm S k _
  | peek k f q ih =>
    simp only [psnLift, TM2.stepAux]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [psnLift, TM2.stepAux]
    convert ih (f v (S k).head?) (Function.update S k (S k).tail) using 2
    all_goals first | rfl | exact psnStk_update tm S k _
  | load f q ih =>
    simp only [psnLift, TM2.stepAux]
    exact ih (f v) S
  | branch p q1 q2 ih1 ih2 =>
    simp only [psnLift, TM2.stepAux]
    cases p v <;> simp [ih1, ih2]
  | goto f => rfl
  | halt => rfl

def psnCfg (tm : FinTM2) (c : TM2.Cfg tm.Γ tm.Λ tm.σ) :
    TM2.Cfg (psnΓ tm) (tm.Λ ⊕ Fin 3) (tm.σ × Option Bool) :=
  ⟨c.l.map Sum.inl, (c.var, none), psnStk tm c.stk⟩

theorem psnStep (tm : FinTM2) (e : tm.Γ tm.k₀ ≃ Bool) (c : TM2.Cfg tm.Γ tm.Λ tm.σ) :
    (psnMachine tm e).step (psnCfg tm c) = (tm.step c).map (psnCfg tm) := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => rfl
  | some l =>
    show some (TM2.stepAux (psnLift tm (tm.m l)) (v, none) (psnStk tm S)) = _
    rw [psnLift_stepAux]
    rfl

theorem psnIter (tm : FinTM2) (e : tm.Γ tm.k₀ ≃ Bool) (n : ℕ) (o : Option (TM2.Cfg tm.Γ tm.Λ tm.σ)) :
    (flip Option.bind (psnMachine tm e).step)^[n] (o.map (psnCfg tm)) =
      ((flip Option.bind tm.step)^[n] o).map (psnCfg tm) := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih =>
    erw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have : (flip Option.bind (psnMachine tm e).step) (o.map (psnCfg tm)) =
        (((flip Option.bind tm.step) o).map (psnCfg tm)) := by
      cases o with
      | none => rfl
      | some c => exact psnStep tm e c
    erw [this]
    exact ih _

def pst (tm : FinTM2) (I : List (tm.Γ tm.k₀)) (A : List Bool) : ∀ k : Option tm.K, List (psnΓ tm k)
  | none => A
  | some k => if h : k = tm.k₀ then h ▸ I else []

theorem pst_I (tm : FinTM2) (I A) : pst tm I A (some tm.k₀) = I := by simp [pst]
theorem pst_A (tm : FinTM2) (I A) : pst tm I A none = A := rfl

theorem pst_updI (tm : FinTM2) (I A I') :
    Function.update (pst tm I A) (some tm.k₀) I' = pst tm I' A := by
  funext k'
  cases k' with
  | none => rw [Function.update_of_ne (by simp)]; rfl
  | some k =>
    by_cases h : k = tm.k₀
    · subst h; rw [Function.update_self]; simp [pst]
    · rw [Function.update_of_ne (by simpa using h)]; simp [pst, h]

theorem pst_updA (tm : FinTM2) (I A A') :
    Function.update (pst tm I A) none A' = pst tm I A' := by
  funext k'
  cases k' with
  | none => rw [Function.update_self]; rfl
  | some k => rw [Function.update_of_ne (by simp)]; rfl

theorem psnS1 (tm : FinTM2) (e : tm.Γ tm.k₀ ≃ Bool) (v : tm.σ) (q : Option Bool) (b : Bool)
    (I : List (tm.Γ tm.k₀)) (A : List Bool) :
    (psnMachine tm e).step ⟨some (Sum.inr 0), (v, q), pst tm (e.symm true :: e.symm b :: I) A⟩ =
      some ⟨some (Sum.inr 0), (v, some b), pst tm I (b :: A)⟩ := by
  show some (TM2.stepAux _ _ _) = _
  simp [psnMachine, TM2.stepAux, pst_I, pst_A, pst_updI, pst_updA]
  rfl

theorem psnS2 (tm : FinTM2) (e : tm.Γ tm.k₀ ≃ Bool) (v : tm.σ) (q : Option Bool)
    (I : List (tm.Γ tm.k₀)) (A : List Bool) :
    (psnMachine tm e).step ⟨some (Sum.inr 0), (v, q), pst tm (e.symm false :: I) A⟩ =
      some ⟨some (Sum.inr 1), (v, some false), pst tm I A⟩ := by
  show some (TM2.stepAux _ _ _) = _
  simp [psnMachine, TM2.stepAux, pst_I, pst_A, pst_updI, pst_updA]
  rfl

theorem psnS3 (tm : FinTM2) (e : tm.Γ tm.k₀ ≃ Bool) (v : tm.σ) (q : Option Bool) (c : Bool)
    (I : List (tm.Γ tm.k₀)) (A : List Bool) :
    (psnMachine tm e).step ⟨some (Sum.inr 1), (v, q), pst tm (e.symm c :: I) A⟩ =
      some ⟨some (Sum.inr 1), (v, some c), pst tm I A⟩ := by
  show some (TM2.stepAux _ _ _) = _
  simp [psnMachine, TM2.stepAux, pst_I, pst_A, pst_updI, pst_updA]
  rfl

theorem psnS3' (tm : FinTM2) (e : tm.Γ tm.k₀ ≃ Bool) (v : tm.σ) (q : Option Bool)
    (A : List Bool) :
    (psnMachine tm e).step ⟨some (Sum.inr 1), (v, q), pst tm [] A⟩ =
      some ⟨some (Sum.inr 2), (v, none), pst tm [] A⟩ := by
  show some (TM2.stepAux _ _ _) = _
  simp [psnMachine, TM2.stepAux, pst_I, pst_A, pst_updI, pst_updA]
  rfl

theorem psnS4 (tm : FinTM2) (e : tm.Γ tm.k₀ ≃ Bool) (v : tm.σ) (q : Option Bool) (a : Bool)
    (I : List (tm.Γ tm.k₀)) (A : List Bool) :
    (psnMachine tm e).step ⟨some (Sum.inr 2), (v, q), pst tm I (a :: A)⟩ =
      some ⟨some (Sum.inr 2), (v, some a), pst tm (e.symm a :: I) A⟩ := by
  show some (TM2.stepAux _ _ _) = _
  simp [psnMachine, TM2.stepAux, pst_I, pst_A, pst_updI, pst_updA]
  rfl

theorem psnS4' (tm : FinTM2) (e : tm.Γ tm.k₀ ≃ Bool) (v : tm.σ) (q : Option Bool)
    (I : List (tm.Γ tm.k₀)) :
    (psnMachine tm e).step ⟨some (Sum.inr 2), (v, q), pst tm I []⟩ =
      some ⟨some (Sum.inl tm.main), (v, none), pst tm I []⟩ := by
  show some (TM2.stepAux _ _ _) = _
  simp [psnMachine, TM2.stepAux, pst_I, pst_A, pst_updI, pst_updA]
  rfl

theorem psnFlip {α : Type} (f : α → Option α) (c : α) : flip Option.bind f (some c) = f c := rfl

open NPcoNP.BitstringEncoding in
theorem psnL0 (tm : FinTM2) (e : tm.Γ tm.k₀ ≃ Bool) (v : tm.σ) (rest : List Bool) :
    ∀ (ys : List Bool) (q : Option Bool) (A : List Bool), ∃ q' : Option Bool,
    (flip Option.bind (psnMachine tm e).step)^[ys.length]
      (some ⟨some (Sum.inr 0), (v, q), pst tm (List.map e.symm (delimit ys ++ rest)) A⟩) =
    some ⟨some (Sum.inr 0), (v, q'), pst tm (List.map e.symm (false :: rest)) (ys.reverse ++ A)⟩ := by
  intro ys
  induction ys with
  | nil => intro q A; exact ⟨q, by simp [delimit]⟩
  | cons b l ih =>
    intro q A
    have h1 : delimit (b :: l) ++ rest = true :: b :: (delimit l ++ rest) := rfl
    rw [h1, List.map_cons, List.map_cons, List.length_cons, Function.iterate_succ_apply]
    have h2 := psnS1 tm e v q b (List.map e.symm (delimit l ++ rest)) A
    erw [psnFlip, h2]
    obtain ⟨q', h⟩ := ih (some b) (b :: A)
    exact ⟨q', by rw [h]; simp⟩

theorem psnL1 (tm : FinTM2) (e : tm.Γ tm.k₀ ≃ Bool) (v : tm.σ) (A : List Bool) :
    ∀ (rest : List Bool) (q : Option Bool),
    (flip Option.bind (psnMachine tm e).step)^[rest.length + 1]
      (some ⟨some (Sum.inr 1), (v, q), pst tm (List.map e.symm rest) A⟩) =
    some ⟨some (Sum.inr 2), (v, none), pst tm [] A⟩ := by
  intro rest
  induction rest with
  | nil =>
    intro q
    simp only [List.length_nil, zero_add, Function.iterate_one]
    erw [psnFlip, psnS3' tm e v q A]
  | cons c r ih =>
    intro q
    rw [List.map_cons, List.length_cons, Function.iterate_succ_apply]
    erw [psnFlip, psnS3 tm e v q c]
    exact ih (some c)

theorem psnL2 (tm : FinTM2) (e : tm.Γ tm.k₀ ≃ Bool) (v : tm.σ) :
    ∀ (A : List Bool) (I : List (tm.Γ tm.k₀)) (q : Option Bool),
    (flip Option.bind (psnMachine tm e).step)^[A.length + 1]
      (some ⟨some (Sum.inr 2), (v, q), pst tm I A⟩) =
    some ⟨some (Sum.inl tm.main), (v, none), pst tm (List.map e.symm A.reverse ++ I) []⟩ := by
  intro A
  induction A with
  | nil =>
    intro I q
    simp only [List.length_nil, zero_add, Function.iterate_one]
    erw [psnFlip, psnS4' tm e v q I]
    simp
  | cons a A ih =>
    intro I q
    rw [List.length_cons, Function.iterate_succ_apply]
    erw [psnFlip, psnS4 tm e v q a]
    rw [ih]
    simp

theorem psnInitM (tm : FinTM2) (e : tm.Γ tm.k₀ ≃ Bool) (s : List (tm.Γ tm.k₀)) :
    initList (psnMachine tm e) s =
      ⟨some (Sum.inr 0), (tm.initialState, none), pst tm s []⟩ := by
  unfold initList
  congr 1
  funext k'
  cases k' with
  | none => simp [pst]
  | some k =>
    by_cases h : k = tm.k₀
    · subst h; simp [pst]
    · simp [pst, h]

theorem psnInitT (tm : FinTM2) (e : tm.Γ tm.k₀ ≃ Bool) (s : List (tm.Γ tm.k₀)) :
    psnCfg tm (initList tm s) =
      ⟨some (Sum.inl tm.main), (tm.initialState, none), pst tm s []⟩ := by
  unfold psnCfg initList
  simp only [Option.map_some]
  congr 1
  funext k'
  cases k' with
  | none => simp [psnStk, pst]
  | some k =>
    by_cases h : k = tm.k₀
    · subst h; simp [pst, psnStk]
    · simp [pst, psnStk, h]

theorem psnHalt (tm : FinTM2) (e : tm.Γ tm.k₀ ≃ Bool) (z : List (tm.Γ tm.k₁)) :
    psnCfg tm (haltList tm z) = haltList (psnMachine tm e) z := by
  unfold psnCfg haltList
  simp only [Option.map_none]
  congr 1
  funext k'
  cases k' with
  | none => simp [psnStk]
  | some k =>
    by_cases h : k = tm.k₁
    · subst h; simp [psnStk]
    · simp [psnStk, h]

open NPcoNP.BitstringEncoding in
theorem psnPre (tm : FinTM2) (e : tm.Γ tm.k₀ ≃ Bool) (ys rest : List Bool) :
    (flip Option.bind (psnMachine tm e).step)^[2 * ys.length + rest.length + 3]
      (some (initList (psnMachine tm e) (List.map e.symm (delimit ys ++ rest)))) =
    some (psnCfg tm (initList tm (List.map e.symm ys))) := by
  rw [psnInitM, psnInitT tm e]
  obtain ⟨q', h0⟩ := psnL0 tm e tm.initialState rest ys none []
  have e1 : 2 * ys.length + rest.length + 3 =
      (ys.length + 1) + ((rest.length + 1) + (1 + ys.length)) := by omega
  rw [e1, Function.iterate_add_apply _ (ys.length + 1) ((rest.length + 1) + (1 + ys.length)),
    Function.iterate_add_apply _ (rest.length + 1) (1 + ys.length),
    Function.iterate_add_apply _ 1 ys.length]
  erw [h0]
  rw [Function.iterate_one]
  have h2 := psnS2 tm e tm.initialState q' (List.map e.symm rest) ys.reverse
  simp only [List.map_cons, List.append_nil] at h2 ⊢
  have h3 := psnL2 tm e tm.initialState ys.reverse [] none
  rw [List.length_reverse] at h3
  erw [psnFlip, h2, psnL1 tm e tm.initialState ys.reverse rest (some false), h3]
  simp
  rfl

theorem psnMono (T : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : T.eval a ≤ T.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

open NPcoNP NPcoNP.BitstringEncoding in
theorem psnPoly (L : List Bool → Bool) (hL : IsPolyTime L) :
    IsPolyTime (fun p : List Bool × List Bool => L p.1) := by
  obtain ⟨h⟩ := hL
  refine ⟨{ tm := psnMachine h.tm h.inputAlphabet
            inputAlphabet := h.inputAlphabet
            outputAlphabet := h.outputAlphabet
            time := Polynomial.X + Polynomial.C 2 + h.time
            outputsFun := ?_ }⟩
  rintro ⟨x, w⟩
  have hm := h.outputsFun x
  have hpre := psnPre h.tm h.inputAlphabet (bitEncode x) (bitEncode w)
  obtain ⟨⟨k, hk⟩, hle⟩ := hm
  have hk' := psnIter h.tm h.inputAlphabet k
    (some (initList h.tm (List.map h.inputAlphabet.invFun (bitEncode x))))
  erw [hk] at hk'
  simp only [Option.map_some, psnHalt h.tm h.inputAlphabet] at hk'
  have hx : (bitEncode x).length = 3 * x.length := length_bitEncode_bitstring x
  have hw : (bitEncode w).length = 3 * w.length := length_bitEncode_bitstring w
  have hlen : (delimit (bitEncode x) ++ bitEncode w).length = 6 * x.length + 3 * w.length + 1 := by
    rw [List.length_append, length_delimit, hx, hw]; omega
  refine ⟨⟨k + (2 * (bitEncode x).length + (bitEncode w).length + 3), ?_⟩, ?_⟩
  · show (flip Option.bind (psnMachine h.tm h.inputAlphabet).step)^[k + (2 * (bitEncode x).length +
        (bitEncode w).length + 3)]
      (some (initList (psnMachine h.tm h.inputAlphabet)
        (List.map h.inputAlphabet.symm (delimit (bitEncode x) ++ bitEncode w)))) = _
    rw [Function.iterate_add_apply]
    erw [hpre, hk']
    exact congrArg some (psnHalt h.tm h.inputAlphabet _)
  · have hle' : k ≤ Polynomial.eval (bitEncode x).length h.time := hle
    have hmono := psnMono h.time (a := (bitEncode x).length)
      (b := (delimit (bitEncode x) ++ bitEncode w).length) (by omega)
    show k + (2 * (bitEncode x).length + (bitEncode w).length + 3) ≤
      Polynomial.eval (delimit (bitEncode x) ++ bitEncode w).length
        (Polynomial.X + Polynomial.C 2 + h.time)
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    omega

theorem cpSet : { L | Lᶜ ∈ NPcoNP.P } ⊆ NPcoNP.P := by
  intro L hL
  have h : NPcoNP.IsPolyTime (fun x => !(Lᶜ x)) := cpPoly _ hL
  have : (fun x => !(Lᶜ x)) = L := by
    funext x; simp
  rw [this] at h
  exact h

theorem cpeEq : { L | Lᶜ ∈ NPcoNP.P } = NPcoNP.P := by
  apply Set.Subset.antisymm cpSet
  intro L hL
  have h : NPcoNP.IsPolyTime (fun x => !(L x)) := cpPoly _ hL
  exact h

theorem solution : NPcoNP.P ⊆ NPcoNP.coNP := by
  intro L hL
  have h1 : Lᶜ ∈ NPcoNP.P := by
    have : L ∈ { L | Lᶜ ∈ NPcoNP.P } := by rw [cpeEq]; exact hL
    exact this
  refine ⟨0, fun p => Lᶜ p.1, psnPoly _ h1, fun x => ?_⟩
  constructor
  · intro hx
    exact ⟨[], by simp, hx⟩
  · rintro ⟨w, -, hw⟩
    exact hw
