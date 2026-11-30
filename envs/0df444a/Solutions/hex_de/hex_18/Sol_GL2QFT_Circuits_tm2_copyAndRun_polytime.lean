-- Prove2me | solution 1 for GL2QFT.Circuits.tm2_copyAndRun_polytime
-- status  : ACCEPTED   (prove)
-- author  : @dmitry
-- created : 2026-11-29T18:28:28.833715+00:00
-- url     : https://prove2.me/submissions/7cdcfede-2260-4852-ac63-5edf136ca8d8

import Definitions.hex_37.hex_1b.Def_GL2QFT_Circuits_Combinators
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime

set_option autoImplicit false

noncomputable section

open Classical
open GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity

namespace GL2QFT_CopyRun_Aux

open Turing Polynomial Function
open OAI.MetricKMedian.Binary

/-! ### Part 1: Finite-TM2 Composition, Fanout, and Output-Length Bounds -/

section TM2Plumbing

def tmPushes {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + tmPushes q
  | .peek _ _ q => tmPushes q
  | .pop _ _ q => tmPushes q
  | .load _ q => tmPushes q
  | .branch _ q r => max (tmPushes q) (tmPushes r)
  | .goto _ => 0
  | .halt => 0

def tmVolume {K : Type} [Fintype K] {Γ : K → Type} (s : ∀ k, List (Γ k)) : ℕ :=
  ∑ k : K, (s k).length

lemma tmVolume_update {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type}
    (s : ∀ k, List (Γ k)) (k : K) (v : List (Γ k)) :
    tmVolume (Function.update s k v) + (s k).length = tmVolume s + v.length := by
  unfold tmVolume
  have he : (fun j => (Function.update s k v j).length) =
      Function.update (fun j => (s j).length) k v.length := by
    funext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  rw [he, Finset.sum_update_of_mem (Finset.mem_univ k)]
  have hh := Finset.sum_erase_add (Finset.univ : Finset K) (fun j => (s j).length)
    (Finset.mem_univ k)
  simp only [Finset.sdiff_singleton_eq_erase]
  omega

lemma stepAux_tmVolume {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (s : ∀ k, List (Γ k)) :
    tmVolume (TM2.stepAux q v s).stk ≤ tmVolume s + tmPushes q := by
  induction q generalizing v s with
  | push k g q ih =>
    have h := ih v (Function.update s k (g v :: s k))
    have hv := tmVolume_update s k (g v :: s k)
    simp only [List.length_cons] at hv
    simpa only [TM2.stepAux, tmPushes, Nat.add_assoc] using
      (by omega : tmVolume (TM2.stepAux q v (Function.update s k (g v :: s k))).stk ≤
        tmVolume s + (1 + tmPushes q))
  | peek k g q ih => exact ih _ _
  | pop k g q ih =>
    have h := ih (g v (s k).head?) (Function.update s k (s k).tail)
    have hv := tmVolume_update s k (s k).tail
    have hl := List.length_tail (l := s k)
    simp only [TM2.stepAux, tmPushes]
    omega
  | load g q ih => exact ih _ _
  | branch g q r ihq ihr =>
    cases hg : g v
    · simpa only [TM2.stepAux, hg, Bool.false_eq_true, Bool.cond_false, tmPushes] using
        (ihr v s).trans (Nat.add_le_add_left (le_max_right (tmPushes q) _) _)
    · simpa only [TM2.stepAux, hg, Bool.cond_true, tmPushes] using
        (ihq v s).trans (Nat.add_le_add_left (le_max_left _ (tmPushes r)) _)
  | goto g => simp only [TM2.stepAux, tmPushes, Nat.add_zero, le_rfl]
  | halt => simp only [TM2.stepAux, tmPushes, Nat.add_zero, le_rfl]

def tmGrowth (tm : FinTM2) : ℕ :=
  @Finset.univ tm.Λ tm.ΛFin |>.sum fun l => tmPushes (tm.m l)

lemma finTM2_step_volume (tm : FinTM2) (a b : tm.Cfg) (h : tm.step a = some b) :
    @tmVolume tm.K tm.kFin tm.Γ b.stk ≤ @tmVolume tm.K tm.kFin tm.Γ a.stk + tmGrowth tm := by
  let _ := tm.kDecidableEq
  let _ := tm.kFin
  let _ := tm.ΛFin
  rcases a with ⟨l, v, s⟩
  cases l with
  | none => cases h
  | some l =>
    have hb : b = TM2.stepAux (tm.m l) v s := (Option.some.inj h).symm
    rw [hb]
    exact (stepAux_tmVolume _ _ _).trans (Nat.add_le_add_left
      (Finset.single_le_sum (f := fun x => tmPushes (tm.m x))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)) _)

lemma finTM2_trace_volume (tm : FinTM2) {n : ℕ} {a b : tm.Cfg}
    (h : Trace tm.step n a b) :
    @tmVolume tm.K tm.kFin tm.Γ b.stk ≤
      @tmVolume tm.K tm.kFin tm.Γ a.stk + n * tmGrowth tm := by
  induction h with
  | refl => simp
  | @cons n a b c hab hbc ih =>
    have hs := finTM2_step_volume tm a b hab
    calc
      _ ≤ @tmVolume tm.K tm.kFin tm.Γ b.stk + n * tmGrowth tm := ih
      _ ≤ @tmVolume tm.K tm.kFin tm.Γ a.stk + (n + 1) * tmGrowth tm := by rw [Nat.add_mul]; omega

lemma tmVolume_initList (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    @tmVolume tm.K tm.kFin tm.Γ (initList tm s).stk = s.length := by
  let _ := tm.kDecidableEq
  let _ := tm.kFin
  unfold tmVolume
  have he : (fun k => ((initList tm s).stk k).length) =
      fun k => if k = tm.k₀ then s.length else 0 := by
    funext k
    by_cases h : k = tm.k₀
    · subst h; simp [initList]
    · simp [initList, h]
  rw [he, Finset.sum_ite_eq']
  simp

lemma tmVolume_haltList (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    @tmVolume tm.K tm.kFin tm.Γ (haltList tm s).stk = s.length := by
  let _ := tm.kDecidableEq
  let _ := tm.kFin
  unfold tmVolume
  have he : (fun k => ((haltList tm s).stk k).length) =
      fun k => if k = tm.k₁ then s.length else 0 := by
    funext k
    by_cases h : k = tm.k₁
    · subst h; simp [haltList]
    · simp [haltList, h]
  rw [he, Finset.sum_ite_eq']
  simp

lemma finTM2_output_length (tm : FinTM2) {s : List (tm.Γ tm.k₀)} {t : List (tm.Γ tm.k₁)} {n : ℕ}
    (h : TM2OutputsInTime tm s (some t) n) :
    t.length ≤ s.length + n * tmGrowth tm := by
  have ht : Trace tm.step h.steps (initList tm s) (haltList tm t) :=
    Trace.of_iterate h.evals_in_steps
  have hv := finTM2_trace_volume tm ht
  rw [tmVolume_initList, tmVolume_haltList] at hv
  exact hv.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h.steps_le_m) _)

structure DepEmbedding (K L S : Type) {Γ : K → Type}
    (K' L' S' : Type) {Γ' : K' → Type} [DecidableEq K] [DecidableEq K'] where
  key : K → K'
  eΓ : ∀ k, Γ k ≃ Γ' (key k)
  read : S' → S
  write : S' → S → S'
  state : S → S'
  read_state : ∀ v, read (state v) = v
  write_state : ∀ v w, write (state v) w = state w
  stack : (∀ k, List (Γ k)) → (∀ k', List (Γ' k'))
  stack_key : ∀ s k, stack s (key k) = (s k).map (eΓ k)
  stack_update : ∀ s k x,
    stack (Function.update s k x) = Function.update (stack s) (key k) (x.map (eΓ k))
  label : L → L'
  halted : Option L'
  stop : TM2.Stmt Γ' L' S'
  stop_spec : ∀ v s, TM2.stepAux stop (state v) (stack s) = ⟨halted, state v, stack s⟩

namespace DepEmbedding
variable {K L S : Type} {Γ : K → Type} {K' L' S' : Type} {Γ' : K' → Type}
variable [DecidableEq K] [DecidableEq K']
variable (E : DepEmbedding K L S K' L' S' (Γ := Γ) (Γ' := Γ'))

def stmt : TM2.Stmt Γ L S → TM2.Stmt Γ' L' S'
  | .push k f q => .push (E.key k) (fun v => E.eΓ k (f (E.read v))) (stmt q)
  | .peek k f q => .peek (E.key k) (fun v x => E.write v (f (E.read v) (x.map (E.eΓ k).symm))) (stmt q)
  | .pop k f q => .pop (E.key k) (fun v x => E.write v (f (E.read v) (x.map (E.eΓ k).symm))) (stmt q)
  | .load f q => .load (fun v => E.write v (f (E.read v))) (stmt q)
  | .branch f q r => .branch (fun v => f (E.read v)) (stmt q) (stmt r)
  | .goto f => .goto (fun v => E.label (f (E.read v)))
  | .halt => E.stop

def cfg (a : TM2.Cfg Γ L S) : TM2.Cfg Γ' L' S' :=
  ⟨a.l.elim E.halted (fun l => some (E.label l)), E.state a.var, E.stack a.stk⟩

lemma stepAux_stmt (q : TM2.Stmt Γ L S) (v : S) (s : ∀ k, List (Γ k)) :
    TM2.stepAux (E.stmt q) (E.state v) (E.stack s) = E.cfg (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push k f q ih =>
    simp only [stmt, TM2.stepAux, E.read_state, E.stack_key, ← List.map_cons, ← E.stack_update]
    exact ih _ _
  | peek k f q ih =>
    simp only [stmt, TM2.stepAux, E.read_state, E.stack_key, List.head?_map, Option.map_map,
      Function.comp_def, Equiv.symm_apply_apply, Option.map_id', E.write_state]
    exact ih _ _
  | pop k f q ih =>
    simp only [stmt, TM2.stepAux, E.read_state, E.stack_key, List.head?_map, Option.map_map,
      Function.comp_def, Equiv.symm_apply_apply, Option.map_id', E.write_state, ← List.map_tail,
      ← E.stack_update]
    exact ih _ _
  | load f q ih =>
    simp only [stmt, TM2.stepAux, E.read_state, E.write_state]
    exact ih _ _
  | branch f q r ihq ihr =>
    cases h : f v <;> simp only [stmt, TM2.stepAux, E.read_state, h, Bool.cond_false, Bool.cond_true]
    · exact ihr _ _
    · exact ihq _ _
  | goto f => simp only [stmt, TM2.stepAux, E.read_state, cfg, Option.elim_some]
  | halt => exact E.stop_spec v s

lemma step_cfg (m : L → TM2.Stmt Γ L S) (m' : L' → TM2.Stmt Γ' L' S')
    (hm : ∀ l, m' (E.label l) = E.stmt (m l))
    (a b : TM2.Cfg Γ L S) (h : TM2.step m a = some b) :
    TM2.step m' (E.cfg a) = some (E.cfg b) := by
  rcases a with ⟨l, v, s⟩
  cases l with
  | none => cases h
  | some l =>
    have hb : b = TM2.stepAux (m l) v s := (Option.some.inj h).symm
    subst b
    simp only [cfg, Option.elim_some, TM2.step, hm]
    exact congrArg some (E.stepAux_stmt (m l) v s)

lemma trace (m : L → TM2.Stmt Γ L S) (m' : L' → TM2.Stmt Γ' L' S')
    (hm : ∀ l, m' (E.label l) = E.stmt (m l))
    {n : ℕ} {a b : TM2.Cfg Γ L S} (h : Trace (TM2.step m) n a b) :
    Trace (TM2.step m') n (E.cfg a) (E.cfg b) :=
  h.map E.cfg (E.step_cfg m m' hm)

end DepEmbedding

lemma dep_cfg_ext {K : Type} {Γ : K → Type} {L S : Type} {a b : TM2.Cfg Γ L S}
    (hl : a.l = b.l) (hv : a.var = b.var) (hs : a.stk = b.stk) : a = b := by
  cases a; cases b; cases hl; cases hv; cases hs; rfl

lemma list_map_equiv_refl {α : Type*} (l : List α) : l.map (Equiv.refl α) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (a :: ·) ih


namespace TM2Fanout
variable {f1 f2 : Str → Str}
variable (M : TM2ComputableInPolyTime (id : Str → Str) (id : Str → Str) f1)
variable (N : TM2ComputableInPolyTime (id : Str → Str) (id : Str → Str) f2)

abbrev Key := M.tm.K ⊕ (N.tm.K ⊕ Fin 3)

@[reducible] def Γ : Key M N → Type
  | .inl k => M.tm.Γ k
  | .inr (.inl k) => N.tm.Γ k
  | .inr (.inr _) => Bool

local instance : DecidableEq M.tm.K := M.tm.kDecidableEq
local instance : Fintype M.tm.K := M.tm.kFin
local instance : Fintype M.tm.Λ := M.tm.ΛFin
local instance : Fintype M.tm.σ := M.tm.σFin
local instance : Fintype (M.tm.Γ M.tm.k₀) := M.tm.Γk₀Fin
local instance : DecidableEq N.tm.K := N.tm.kDecidableEq
local instance : Fintype N.tm.K := N.tm.kFin
local instance : Fintype N.tm.Λ := N.tm.ΛFin
local instance : Fintype N.tm.σ := N.tm.σFin
local instance : Fintype (N.tm.Γ N.tm.k₀) := N.tm.Γk₀Fin

abbrev Label := M.tm.Λ ⊕ (N.tm.Λ ⊕ Fin 6)
abbrev State := M.tm.σ × N.tm.σ × Option Bool

abbrev inpKey : Key M N := .inr (.inr 0)
abbrev bufKey : Key M N := .inr (.inr 1)
abbrev outKey : Key M N := .inr (.inr 2)

abbrev phLabel (i : Fin 6) : Label M N := .inr (.inr i)
def clean (v : State M N) : State M N := (v.1, v.2.1, none)
abbrev Cfg := TM2.Cfg (Γ M N) (Label M N) (State M N)

def leftStack (nStk : ∀ k, List (N.tm.Γ k)) (s : ∀ k, List (M.tm.Γ k)) : ∀ k', List (Γ M N k')
  | .inl k => s k
  | .inr (.inl k) => nStk k
  | .inr (.inr _) => []

def left (nStk : ∀ k, List (N.tm.Γ k)) :
    DepEmbedding M.tm.K M.tm.Λ M.tm.σ (Key M N) (Label M N) (State M N)
      (Γ := M.tm.Γ) (Γ' := Γ M N) where
  key := Sum.inl
  eΓ _ := Equiv.refl _
  read := Prod.fst
  write v x := (x, v.2)
  state v := (v, N.tm.initialState, none)
  read_state _ := rfl
  write_state _ _ := rfl
  stack := leftStack M N nStk
  stack_key s k := (list_map_equiv_refl (s k)).symm
  stack_update s k x := by
    funext j
    rcases j with j | j
    · by_cases h : j = k
      · subst h
        dsimp [leftStack]
        rw [Function.update_self, Function.update_self]
        exact (list_map_equiv_refl x).symm
      · dsimp [leftStack]
        rw [Function.update_of_ne h, Function.update_of_ne (fun he => h (Sum.inl.inj he))]
        rfl
    · rcases j with j | j <;> dsimp [leftStack] <;> rw [Function.update_of_ne (by simp)] <;> rfl
  label := Sum.inl
  halted := some (.inr (.inl N.tm.main))
  stop := .goto (fun _ => .inr (.inl N.tm.main))
  stop_spec _ _ := rfl

def rightStack (mStk : ∀ k, List (M.tm.Γ k)) (s : ∀ k, List (N.tm.Γ k)) : ∀ k', List (Γ M N k')
  | .inl k => mStk k
  | .inr (.inl k) => s k
  | .inr (.inr _) => []

def right (mStk : ∀ k, List (M.tm.Γ k)) :
    DepEmbedding N.tm.K N.tm.Λ N.tm.σ (Key M N) (Label M N) (State M N)
      (Γ := N.tm.Γ) (Γ' := Γ M N) where
  key k := .inr (.inl k)
  eΓ _ := Equiv.refl _
  read v := v.2.1
  write v x := (v.1, x, v.2.2)
  state v := (M.tm.initialState, v, none)
  read_state _ := rfl
  write_state _ _ := rfl
  stack := rightStack M N mStk
  stack_key s k := (list_map_equiv_refl (s k)).symm
  stack_update s k x := by
    funext j
    rcases j with j | j
    · dsimp [rightStack]
      rw [Function.update_of_ne (by simp)]
      rfl
    · rcases j with j | j
      · by_cases h : j = k
        · subst h
          dsimp [rightStack]
          rw [Function.update_self, Function.update_self]
          exact (list_map_equiv_refl x).symm
        · dsimp [rightStack]
          rw [Function.update_of_ne h, Function.update_of_ne (fun he => h (Sum.inl.inj (Sum.inr.inj he)))]
          rfl
      · dsimp [rightStack]
        rw [Function.update_of_ne (by simp)]
        rfl
  label l := .inr (.inl l)
  halted := some (phLabel M N 2)
  stop := .goto (fun _ => phLabel M N 2)
  stop_spec _ _ := rfl

lemma left_stmt_indep (n1 n2 : ∀ k, List (N.tm.Γ k)) (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) :
    (left M N n1).stmt q = (left M N n2).stmt q := by
  induction q <;> simp_all [DepEmbedding.stmt, left] <;> rfl

lemma right_stmt_indep (m1 m2 : ∀ k, List (M.tm.Γ k)) (q : TM2.Stmt N.tm.Γ N.tm.Λ N.tm.σ) :
    (right M N m1).stmt q = (right M N m2).stmt q := by
  induction q <;> simp_all [DepEmbedding.stmt, right] <;> rfl

def phaseStmt : Fin 6 → TM2.Stmt (Γ M N) (Label M N) (State M N)
  | 0 =>
    .pop (inpKey M N) (fun v c => (v.1, v.2.1, c))
      (.branch (fun v => v.2.2.isSome)
        (.push (bufKey M N) (fun v => v.2.2.getD false)
          (.load (clean M N) (.goto (fun _ => phLabel M N 0))))
        (.load (clean M N) (.goto (fun _ => phLabel M N 1))))
  | 1 =>
    .pop (bufKey M N) (fun v c => (v.1, v.2.1, c))
      (.branch (fun v => v.2.2.isSome)
        (.push (.inl M.tm.k₀) (fun v => M.inputAlphabet.symm (v.2.2.getD false))
          (.push (.inr (.inl N.tm.k₀)) (fun v => N.inputAlphabet.symm (v.2.2.getD false))
            (.load (clean M N) (.goto (fun _ => phLabel M N 1)))))
        (.load (clean M N) (.goto (fun _ => .inl M.tm.main))))
  | 2 =>
    .pop (.inr (.inl N.tm.k₁)) (fun v c => (v.1, v.2.1, c.map N.outputAlphabet))
      (.branch (fun v => v.2.2.isSome)
        (.push (bufKey M N) (fun v => v.2.2.getD false)
          (.load (clean M N) (.goto (fun _ => phLabel M N 2))))
        (.load (clean M N) (.goto (fun _ => phLabel M N 3))))
  | 3 =>
    .pop (bufKey M N) (fun v c => (v.1, v.2.1, c))
      (.branch (fun v => v.2.2.isSome)
        (.push (outKey M N) (fun v => v.2.2.getD false)
          (.load (clean M N) (.goto (fun _ => phLabel M N 3))))
        (.push (outKey M N) (fun _ => false)
          (.load (clean M N) (.goto (fun _ => phLabel M N 4)))))
  | 4 =>
    .pop (.inl M.tm.k₁) (fun v c => (v.1, v.2.1, c.map M.outputAlphabet))
      (.branch (fun v => v.2.2.isSome)
        (.push (bufKey M N) (fun v => v.2.2.getD false)
          (.load (clean M N) (.goto (fun _ => phLabel M N 4))))
        (.load (clean M N) (.goto (fun _ => phLabel M N 5))))
  | 5 =>
    .pop (bufKey M N) (fun v c => (v.1, v.2.1, c))
      (.branch (fun v => v.2.2.isSome)
        (.push (outKey M N) (fun v => v.2.2.getD false)
          (.push (outKey M N) (fun _ => true)
            (.load (clean M N) (.goto (fun _ => phLabel M N 5)))))
        (.load (clean M N) .halt))

def code : Label M N → TM2.Stmt (Γ M N) (Label M N) (State M N)
  | .inl l => (left M N (fun _ => [])).stmt (M.tm.m l)
  | .inr (.inl l) => (right M N (fun _ => [])).stmt (N.tm.m l)
  | .inr (.inr i) => phaseStmt M N i

def tm : FinTM2 where
  K := Key M N
  kDecidableEq := inferInstance
  k₀ := inpKey M N
  k₁ := outKey M N
  Γ := Γ M N
  Λ := Label M N
  main := phLabel M N 0
  σ := State M N
  initialState := (M.tm.initialState, N.tm.initialState, none)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := code M N

lemma step_eq (l : Label M N) (v : State M N) (s : ∀ k, List (Γ M N k)) :
    (tm M N).step (⟨some l, v, s⟩ : Cfg M N) =
      some (@TM2.stepAux (Key M N) (Γ M N) (Label M N) (State M N) inferInstance (code M N l) v s) :=
  rfl

def stk (ms : ∀ k, List (M.tm.Γ k)) (ns : ∀ k, List (N.tm.Γ k))
    (is bs os : List Bool) : ∀ k, List (Γ M N k)
  | .inl k => ms k
  | .inr (.inl k) => ns k
  | .inr (.inr 0) => is
  | .inr (.inr 1) => bs
  | .inr (.inr 2) => os

lemma stk_update_inp (ms : ∀ k, List (M.tm.Γ k)) (ns : ∀ k, List (N.tm.Γ k))
    (is bs os is' : List Bool) :
    Function.update (stk M N ms ns is bs os) (inpKey M N) is' = stk M N ms ns is' bs os := by
  funext k
  rcases k with k | k
  · rw [Function.update_of_ne (by simp [inpKey])]; rfl
  · rcases k with k | k
    · rw [Function.update_of_ne (by simp [inpKey])]; rfl
    · fin_cases k
      · change Function.update (stk M N ms ns is bs os) (inpKey M N) is' (inpKey M N) = _
        rw [Function.update_self]; rfl
      · rw [Function.update_of_ne (by
          intro h; exact absurd (Fin.val_eq_of_eq (Sum.inr.inj (Sum.inr.inj h))) (by decide))]; rfl
      · rw [Function.update_of_ne (by
          intro h; exact absurd (Fin.val_eq_of_eq (Sum.inr.inj (Sum.inr.inj h))) (by decide))]; rfl

lemma stk_update_buf (ms : ∀ k, List (M.tm.Γ k)) (ns : ∀ k, List (N.tm.Γ k))
    (is bs os bs' : List Bool) :
    Function.update (stk M N ms ns is bs os) (bufKey M N) bs' = stk M N ms ns is bs' os := by
  funext k
  rcases k with k | k
  · rw [Function.update_of_ne (by simp [bufKey])]; rfl
  · rcases k with k | k
    · rw [Function.update_of_ne (by simp [bufKey])]; rfl
    · fin_cases k
      · rw [Function.update_of_ne (by
          intro h; exact absurd (Fin.val_eq_of_eq (Sum.inr.inj (Sum.inr.inj h))) (by decide))]; rfl
      · change Function.update (stk M N ms ns is bs os) (bufKey M N) bs' (bufKey M N) = _
        rw [Function.update_self]; rfl
      · rw [Function.update_of_ne (by
          intro h; exact absurd (Fin.val_eq_of_eq (Sum.inr.inj (Sum.inr.inj h))) (by decide))]; rfl

lemma stk_update_out (ms : ∀ k, List (M.tm.Γ k)) (ns : ∀ k, List (N.tm.Γ k))
    (is bs os os' : List Bool) :
    Function.update (stk M N ms ns is bs os) (outKey M N) os' = stk M N ms ns is bs os' := by
  funext k
  rcases k with k | k
  · rw [Function.update_of_ne (by simp [outKey])]; rfl
  · rcases k with k | k
    · rw [Function.update_of_ne (by simp [outKey])]; rfl
    · fin_cases k
      · rw [Function.update_of_ne (by
          intro h; exact absurd (Fin.val_eq_of_eq (Sum.inr.inj (Sum.inr.inj h))) (by decide))]; rfl
      · rw [Function.update_of_ne (by
          intro h; exact absurd (Fin.val_eq_of_eq (Sum.inr.inj (Sum.inr.inj h))) (by decide))]; rfl
      · change Function.update (stk M N ms ns is bs os) (outKey M N) os' (outKey M N) = _
        rw [Function.update_self]; rfl

lemma stk_update_left (ms : ∀ k, List (M.tm.Γ k)) (ns : ∀ k, List (N.tm.Γ k))
    (is bs os : List Bool) (k : M.tm.K) (v : List (M.tm.Γ k)) :
    Function.update (stk M N ms ns is bs os) (.inl k) v =
      stk M N (Function.update ms k v) ns is bs os := by
  funext j
  rcases j with j | j
  · by_cases h : j = k
    · subst h; dsimp [stk]; rw [Function.update_self, Function.update_self]
    · dsimp [stk]; rw [Function.update_of_ne (fun he => h (Sum.inl.inj he)), Function.update_of_ne h]
      rfl
  · rw [Function.update_of_ne (by simp)]
    rcases j with j | j
    · rfl
    · fin_cases j <;> rfl

lemma stk_update_right (ms : ∀ k, List (M.tm.Γ k)) (ns : ∀ k, List (N.tm.Γ k))
    (is bs os : List Bool) (k : N.tm.K) (v : List (N.tm.Γ k)) :
    Function.update (stk M N ms ns is bs os) (.inr (.inl k)) v =
      stk M N ms (Function.update ns k v) is bs os := by
  funext j
  rcases j with j | j
  · rw [Function.update_of_ne (by simp)]; rfl
  · rcases j with j | j
    · by_cases h : j = k
      · subst h; dsimp [stk]; rw [Function.update_self, Function.update_self]
      · dsimp [stk]; rw [Function.update_of_ne (fun he => h (Sum.inl.inj (Sum.inr.inj he))), Function.update_of_ne h]
        rfl
    · rw [Function.update_of_ne (by simp)]
      fin_cases j <;> rfl

def phCfg (i : Fin 6) (ms : ∀ k, List (M.tm.Γ k)) (ns : ∀ k, List (N.tm.Γ k))
    (is bs os : List Bool) : Cfg M N :=
  ⟨some (phLabel M N i), (M.tm.initialState, N.tm.initialState, none), stk M N ms ns is bs os⟩

lemma init_eq_ph0 (s : List Bool) :
    (initList (tm M N) s : Cfg M N) = phCfg M N 0 (fun _ => []) (fun _ => []) s [] [] := by
  apply dep_cfg_ext <;> try rfl
  funext k
  rcases k with k | k
  · rfl
  · rcases k with k | k
    · rfl
    · fin_cases k <;> rfl

lemma halt_eq (s : List Bool) :
    (haltList (tm M N) s : Cfg M N) = ⟨none, (M.tm.initialState, N.tm.initialState, none),
      stk M N (fun _ => []) (fun _ => []) [] [] s⟩ := by
  apply dep_cfg_ext <;> try rfl
  funext k
  rcases k with k | k
  · rfl
  · rcases k with k | k
    · rfl
    · fin_cases k <;> rfl

lemma copy_run (is bs : List Bool) :
    Trace (tm M N).step (is.length + 1)
      (phCfg M N 0 (fun _ => []) (fun _ => []) is bs [])
      (phCfg M N 1 (fun _ => []) (fun _ => []) [] (is.reverse ++ bs) []) := by
  induction is generalizing bs with
  | nil =>
    refine Trace.cons ?_ (Trace.refl _)
    dsimp only [phCfg]; rw [step_eq]
    apply congrArg some
    dsimp [code, phaseStmt, TM2.stepAux, stk, List.head?, List.tail, Option.isSome, clean]
    rw [stk_update_inp]
  | cons b is ih =>
    refine Trace.cons ?_ (by
      have ih' := ih (b :: bs)
      dsimp only [FinTM2.Cfg] at ih' ⊢
      simpa only [List.length_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append] using ih')
    dsimp only [phCfg]; rw [step_eq]
    apply congrArg some
    dsimp [code, phaseStmt, TM2.stepAux, stk, List.head?, List.tail, Option.isSome,
      Option.getD, clean]
    rw [stk_update_inp, stk_update_buf]; rfl

lemma dist_cons (b : Bool) (bs : List Bool) (ms : ∀ k, List (M.tm.Γ k))
    (ns : ∀ k, List (N.tm.Γ k)) :
    (tm M N).step (phCfg M N 1 ms ns [] (b :: bs) []) =
      some (phCfg M N 1
        (Function.update ms M.tm.k₀ (M.inputAlphabet.symm b :: ms M.tm.k₀))
        (Function.update ns N.tm.k₀ (N.inputAlphabet.symm b :: ns N.tm.k₀)) [] bs []) := by
  dsimp only [phCfg]; rw [step_eq]
  apply congrArg some
  dsimp [code, phaseStmt, TM2.stepAux, stk, List.head?, List.tail, Option.isSome,
    Option.getD, clean]
  rw [stk_update_buf, stk_update_left, stk_update_right]
  dsimp [stk]

lemma dist_run (bs : List Bool) (ms : List (M.tm.Γ M.tm.k₀)) (ns : List (N.tm.Γ N.tm.k₀)) :
    Trace (tm M N).step (bs.length + 1)
      (phCfg M N 1
        (Function.update (fun _ => []) M.tm.k₀ ms)
        (Function.update (fun _ => []) N.tm.k₀ ns) [] bs [])
      ((left M N (Function.update (fun _ => []) N.tm.k₀
          (bs.reverse.map N.inputAlphabet.symm ++ ns))).cfg
        (initList M.tm (bs.reverse.map M.inputAlphabet.symm ++ ms))) := by
  induction bs generalizing ms ns with
  | nil =>
    refine Trace.cons ?_ (Trace.refl _)
    dsimp only [phCfg]; rw [step_eq]
    apply congrArg some
    dsimp [code, phaseStmt, TM2.stepAux, stk, List.head?, List.tail, Option.isSome, clean]
    rw [stk_update_buf]
    apply dep_cfg_ext <;> try rfl
    funext k
    rcases k with k | k
    · by_cases h : k = M.tm.k₀
      · subst h; simp [DepEmbedding.cfg, left, leftStack, initList, stk, Function.update]
      · simp [DepEmbedding.cfg, left, leftStack, initList, stk, Function.update, h]
    · rcases k with k | k
      · by_cases h : k = N.tm.k₀
        · subst h; simp [DepEmbedding.cfg, left, leftStack, initList, stk, Function.update]
        · simp [DepEmbedding.cfg, left, leftStack, initList, stk, Function.update, h]
      · fin_cases k <;> rfl
  | cons b bs ih =>
    have hstep := dist_cons M N b bs (Function.update (fun _ => []) M.tm.k₀ ms)
      (Function.update (fun _ => []) N.tm.k₀ ns)
    simp only [Function.update_idem, Function.update_self] at hstep
    refine Trace.cons hstep ?_
    have ih' := ih (M.inputAlphabet.symm b :: ms) (N.inputAlphabet.symm b :: ns)
    dsimp only [FinTM2.Cfg] at ih' ⊢
    simpa only [List.length_cons, List.reverse_cons, List.map_append, List.map_cons,
      List.map_nil, List.append_assoc, List.singleton_append] using ih'

lemma left_halt_eq_right_init (s : List Bool) :
    (left M N (Function.update (fun _ => []) N.tm.k₀ (s.map N.inputAlphabet.symm))).cfg
        (haltList M.tm ((f1 s).map M.outputAlphabet.symm)) =
      (right M N (Function.update (fun _ => []) M.tm.k₁ ((f1 s).map M.outputAlphabet.symm))).cfg
        (initList N.tm (s.map N.inputAlphabet.symm)) := by
  apply dep_cfg_ext <;> try rfl
  funext k
  rcases k with k | k
  · by_cases h : k = M.tm.k₁
    · subst h; simp [DepEmbedding.cfg, left, leftStack, right, rightStack, haltList, initList, Function.update]
    · simp [DepEmbedding.cfg, left, leftStack, right, rightStack, haltList, initList, Function.update, h]
  · rcases k with k | k
    · by_cases h : k = N.tm.k₀
      · subst h; simp [DepEmbedding.cfg, left, leftStack, right, rightStack, haltList, initList, Function.update]
      · simp [DepEmbedding.cfg, left, leftStack, right, rightStack, haltList, initList, Function.update, h]
    · rfl

lemma right_halt_eq_ph2 (s : List Bool) :
    (right M N (Function.update (fun _ => []) M.tm.k₁ ((f1 s).map M.outputAlphabet.symm))).cfg
        (haltList N.tm ((f2 s).map N.outputAlphabet.symm)) =
      phCfg M N 2
        (Function.update (fun _ => []) M.tm.k₁ ((f1 s).map M.outputAlphabet.symm))
        (Function.update (fun _ => []) N.tm.k₁ ((f2 s).map N.outputAlphabet.symm)) [] [] [] := by
  apply dep_cfg_ext <;> try rfl
  funext k
  rcases k with k | k
  · rfl
  · rcases k with k | k
    · by_cases h : k = N.tm.k₁
      · subst h; simp [DepEmbedding.cfg, right, rightStack, haltList, phCfg, stk, Function.update]
      · simp [DepEmbedding.cfg, right, rightStack, haltList, phCfg, stk, Function.update, h]
    · fin_cases k <;> rfl

lemma drain2_run (ms : ∀ k, List (M.tm.Γ k)) (ns : List (N.tm.Γ N.tm.k₁)) (bs : List Bool) :
    Trace (tm M N).step (ns.length + 1)
      (phCfg M N 2 ms (Function.update (fun _ => []) N.tm.k₁ ns) [] bs [])
      (phCfg M N 3 ms (fun _ => []) [] ((ns.map N.outputAlphabet).reverse ++ bs) []) := by
  induction ns generalizing bs with
  | nil =>
    refine Trace.cons ?_ (Trace.refl _)
    dsimp only [phCfg]; rw [step_eq]
    apply congrArg some
    dsimp [code, phaseStmt, TM2.stepAux, stk]
    rw [Function.update_self]
    dsimp [List.head?, List.tail, Option.map, Option.isSome, clean]
    rw [stk_update_right, Function.update_idem]
    apply dep_cfg_ext <;> try rfl
    funext k
    rcases k with k | k
    · rfl
    · rcases k with k | k
      · by_cases h : k = N.tm.k₁
        · subst h; simp [stk, Function.update]
        · simp [stk, Function.update, h]
      · fin_cases k <;> rfl
  | cons b ns ih =>
    have hstep : (tm M N).step (phCfg M N 2 ms (Function.update (fun _ => []) N.tm.k₁ (b :: ns))
        [] bs []) =
      some (phCfg M N 2 ms (Function.update (fun _ => []) N.tm.k₁ ns)
        [] (N.outputAlphabet b :: bs) []) := by
      dsimp only [phCfg]; rw [step_eq]
      apply congrArg some
      dsimp [code, phaseStmt, TM2.stepAux, stk]
      rw [Function.update_self]
      dsimp [List.head?, List.tail, Option.map, Option.isSome, Option.getD, clean]
      rw [stk_update_right, stk_update_buf, Function.update_idem]
      rfl
    refine Trace.cons hstep ?_
    have ih' := ih (N.outputAlphabet b :: bs)
    dsimp only [FinTM2.Cfg] at ih' ⊢
    simpa only [List.length_cons, List.map_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append] using ih'

lemma emit2_run (ms : ∀ k, List (M.tm.Γ k)) (bs os : List Bool) :
    Trace (tm M N).step (bs.length + 1)
      (phCfg M N 3 ms (fun _ => []) [] bs os)
      (phCfg M N 4 ms (fun _ => []) [] [] (false :: (bs.reverse ++ os))) := by
  induction bs generalizing os with
  | nil =>
    refine Trace.cons ?_ (Trace.refl _)
    dsimp only [phCfg]; rw [step_eq]
    apply congrArg some
    dsimp [code, phaseStmt, TM2.stepAux, stk, List.head?, List.tail, Option.isSome, clean]
    rw [stk_update_buf, stk_update_out]; rfl
  | cons b bs ih =>
    refine Trace.cons ?_ (by
      have ih' := ih (b :: os)
      dsimp only [FinTM2.Cfg] at ih' ⊢
      simpa only [List.length_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append] using ih')
    dsimp only [phCfg]; rw [step_eq]
    apply congrArg some
    dsimp [code, phaseStmt, TM2.stepAux, stk, List.head?, List.tail, Option.isSome,
      Option.getD, clean]
    rw [stk_update_buf, stk_update_out]; rfl

lemma drain1_run (ms : List (M.tm.Γ M.tm.k₁)) (bs os : List Bool) :
    Trace (tm M N).step (ms.length + 1)
      (phCfg M N 4 (Function.update (fun _ => []) M.tm.k₁ ms) (fun _ => []) [] bs os)
      (phCfg M N 5 (fun _ => []) (fun _ => []) [] ((ms.map M.outputAlphabet).reverse ++ bs) os) := by
  induction ms generalizing bs with
  | nil =>
    refine Trace.cons ?_ (Trace.refl _)
    dsimp only [phCfg]; rw [step_eq]
    apply congrArg some
    dsimp [code, phaseStmt, TM2.stepAux, stk]
    rw [Function.update_self]
    dsimp [List.head?, List.tail, Option.map, Option.isSome, clean]
    rw [stk_update_left, Function.update_idem]
    apply dep_cfg_ext <;> try rfl
    funext k
    rcases k with k | k
    · by_cases h : k = M.tm.k₁
      · subst h; simp [stk, Function.update]
      · simp [stk, Function.update, h]
    · rcases k with k | k
      · rfl
      · fin_cases k <;> rfl
  | cons b ms ih =>
    have hstep : (tm M N).step (phCfg M N 4 (Function.update (fun _ => []) M.tm.k₁ (b :: ms))
        (fun _ => []) [] bs os) =
      some (phCfg M N 4 (Function.update (fun _ => []) M.tm.k₁ ms)
        (fun _ => []) [] (M.outputAlphabet b :: bs) os) := by
      dsimp only [phCfg]; rw [step_eq]
      apply congrArg some
      dsimp [code, phaseStmt, TM2.stepAux, stk]
      rw [Function.update_self]
      dsimp [List.head?, List.tail, Option.map, Option.isSome, Option.getD, clean]
      rw [stk_update_left, stk_update_buf, Function.update_idem]
      rfl
    refine Trace.cons hstep ?_
    have ih' := ih (M.outputAlphabet b :: bs)
    dsimp only [FinTM2.Cfg] at ih' ⊢
    simpa only [List.length_cons, List.map_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append] using ih'

lemma emit1_run (bs os : List Bool) :
    Trace (tm M N).step (bs.length + 1)
      (phCfg M N 5 (fun _ => []) (fun _ => []) [] bs os)
      (haltList (tm M N) ((bs.reverse.flatMap fun b => [true, b]) ++ os)) := by
  induction bs generalizing os with
  | nil =>
    refine Trace.cons ?_ (Trace.refl _)
    dsimp only [phCfg]; rw [step_eq, halt_eq]
    apply congrArg some
    dsimp [code, phaseStmt, TM2.stepAux, stk, List.head?, List.tail, Option.isSome, clean]
    rw [stk_update_buf]; rfl
  | cons b bs ih =>
    have hstep : (tm M N).step (phCfg M N 5 (fun _ => []) (fun _ => []) [] (b :: bs) os) =
        some (phCfg M N 5 (fun _ => []) (fun _ => []) [] bs (true :: b :: os)) := by
      dsimp only [phCfg]; rw [step_eq]
      apply congrArg some
      dsimp [code, phaseStmt, TM2.stepAux, stk, List.head?, List.tail, Option.isSome,
        Option.getD, clean]
      rw [stk_update_buf, stk_update_out, stk_update_out]; rfl
    refine Trace.cons hstep ?_
    have ih' := ih (true :: b :: os)
    dsimp only [FinTM2.Cfg] at ih' ⊢
    simpa only [List.length_cons, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_assoc, List.cons_append, List.nil_append]
      using ih'

lemma quote_eq_flatMap (xs ys : List Bool) :
    (xs.flatMap fun b => [true, b]) ++ (false :: ys) = quote xs ++ ys := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simp only [List.flatMap_cons, quote, List.cons_append, List.nil_append]
    exact congrArg (fun l => true :: b :: l) ih

lemma update_nil_eq {α : Type} [DecidableEq α] {β : α → Type} (k₀ : α) :
    Function.update (fun a : α => ([] : List (β a))) k₀ [] = fun _ => [] := by
  funext k
  by_cases h : k = k₀
  · subst h; rw [Function.update_self]
  · rw [Function.update_of_ne h]

noncomputable def fanout :
    TM2ComputableInPolyTime (id : Str → Str) (id : Str → Str)
      (fun s => encodePair id id (f1 s, f2 s)) where
  tm := tm M N
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time :=
    let sb1 := X + M.time * C (tmGrowth M.tm)
    let sb2 := X + N.time * C (tmGrowth N.tm)
    2 * X + M.time + N.time + 2 * sb1 + 2 * sb2 + 8
  outputsFun s := by
    let hM := M.outputsFun s
    let hN := N.outputsFun s
    have tM : Trace M.tm.step hM.steps (initList M.tm (s.map M.inputAlphabet.symm))
        (haltList M.tm ((f1 s).map M.outputAlphabet.symm)) := Trace.of_iterate hM.evals_in_steps
    have tN : Trace N.tm.step hN.steps (initList N.tm (s.map N.inputAlphabet.symm))
        (haltList N.tm ((f2 s).map N.outputAlphabet.symm)) := Trace.of_iterate hN.evals_in_steps
    have hc := copy_run M N s []
    rw [← init_eq_ph0] at hc
    simp only [List.append_nil] at hc
    have hd := dist_run M N s.reverse [] []
    simp only [List.length_reverse, List.reverse_reverse, List.append_nil,
      update_nil_eq] at hd
    have h1 := (left M N (Function.update (fun _ => []) N.tm.k₀ (s.map N.inputAlphabet.symm))).trace
      M.tm.m (tm M N).m (fun l => by
        simp only [tm, code]
        exact left_stmt_indep M N _ _ _) tM
    rw [left_halt_eq_right_init] at h1
    have h2 := (right M N (Function.update (fun _ => []) M.tm.k₁ ((f1 s).map M.outputAlphabet.symm))).trace
      N.tm.m (tm M N).m (fun l => by
        simp only [tm, code]
        exact right_stmt_indep M N _ _ _) tN
    rw [right_halt_eq_ph2] at h2
    have hdr2 := drain2_run M N
      (Function.update (fun _ => []) M.tm.k₁ ((f1 s).map M.outputAlphabet.symm))
      ((f2 s).map N.outputAlphabet.symm) []
    simp only [List.length_map, List.map_map, Function.comp_def, Equiv.apply_symm_apply,
      List.map_id', List.append_nil] at hdr2
    have hem2 := emit2_run M N
      (Function.update (fun _ => []) M.tm.k₁ ((f1 s).map M.outputAlphabet.symm))
      (f2 s).reverse []
    simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at hem2
    have hdr1 := drain1_run M N ((f1 s).map M.outputAlphabet.symm) [] (false :: f2 s)
    simp only [List.length_map, List.map_map, Function.comp_def, Equiv.apply_symm_apply,
      List.map_id', List.append_nil] at hdr1
    have hem1 := emit1_run M N (f1 s).reverse (false :: f2 s)
    simp only [List.length_reverse, List.reverse_reverse, quote_eq_flatMap] at hem1
    have hfull := ((((((hc.trans hd).trans h1).trans h2).trans hdr2).trans hem2).trans hdr1).trans hem1
    dsimp only [FinTM2.Γ, FinTM2.k₀, FinTM2.k₁, tm, inpKey, outKey, Γ, encodePair, id_eq]
    rw [show List.map (Equiv.refl Bool).invFun s = s from list_map_equiv_refl s]
    rw [show List.map (Equiv.refl Bool).invFun (quote (f1 s) ++ f2 s) = quote (f1 s) ++ f2 s from
      list_map_equiv_refl _]
    refine ⟨⟨_, hfull.iterate_eq⟩, ?_⟩
    have hl1 : ((f1 s).map M.outputAlphabet.symm).length ≤
        (s.map M.inputAlphabet.symm).length + (M.time.eval s.length) * tmGrowth M.tm :=
      finTM2_output_length M.tm hM
    have hl2 : ((f2 s).map N.outputAlphabet.symm).length ≤
        (s.map N.inputAlphabet.symm).length + (N.time.eval s.length) * tmGrowth N.tm :=
      finTM2_output_length N.tm hN
    simp only [List.length_map] at hl1 hl2
    have hm1 := hM.steps_le_m
    have hm2 := hN.steps_le_m
    simp only [id_eq] at hm1 hm2
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      Polynomial.eval_C, id_eq]
    omega

end TM2Fanout

end TM2Plumbing

end GL2QFT_CopyRun_Aux

theorem solution {f : Str → Str} (hf : PolyTimeComputable f) :
    PolyTimeComputable (fun xs : Str => (xs.flatMap fun b => [true, b]) ++ [false] ++ f xs) := by
  classical
  obtain ⟨mf⟩ := hf
  let mId : Turing.TM2ComputableInPolyTime (id : Str → Str) (id : Str → Str) id :=
    (OAI.MetricKMedian.Binary.PolyProgram.identity (id : Str → Str)).stock
  let fan : Turing.TM2ComputableInPolyTime (id : Str → Str) (id : Str → Str)
      (fun s => OAI.MetricKMedian.Binary.encodePair id id (s, f s)) :=
    GL2QFT_CopyRun_Aux.TM2Fanout.fanout mId mf
  have hfn : (fun s : Str => (s.flatMap fun b => [true, b]) ++ [false] ++ f s) =
      (fun s => OAI.MetricKMedian.Binary.encodePair id id (s, f s)) := by
    funext s
    rw [List.append_assoc, List.singleton_append, GL2QFT_CopyRun_Aux.TM2Fanout.quote_eq_flatMap]
    rfl
  rw [hfn]
  exact ⟨fan⟩
