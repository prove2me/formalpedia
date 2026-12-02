-- Prove2me | solution 1 for ConstrSOSP.corollary_5_6
-- status  : ACCEPTED   (prove)
-- author  : @YhuiYin
-- created : 2026-12-01T17:36:22.041948+00:00
-- url     : https://prove2.me/submissions/e33adc69-8731-4532-9a5d-1309dde538f1

import Mathlib
import Definitions.hex_14.hex_7a.Def_ConstrSOSP_cellInterp
import Definitions.hex_e9.hex_da.Def_ConstrSOSP_fGrid
import Definitions.hex_a7.hex_e9.Def_OAILP_QF_BitStackRationals
import Definitions.hex_5c.hex_4e.Def_ConstrSOSP_gridColour
import Definitions.hex_06.hex_22.Def_ConstrSOSP_gridArrow
import Definitions.hex_57.hex_f5.Def_ConstrSOSP_cornerVal
import Definitions.hex_40.hex_5c.Def_ConstrSOSP_cornerGrad
import Definitions.hex_73.hex_76.Def_ConstrSOSP_gradVec
import Definitions.hex_cd.hex_db.Def_ConstrSOSP_hessMat
import Definitions.hex_f6.hex_d6.Def_ConstrSOSP_fsigma
import Definitions.hex_30.hex_74.Def_ConstrSOSP_Fnorm
import Definitions.hex_26.hex_72.Def_OAILP_QF_BitStackProcedures
import Theorems.hex_10.hex_71.Thm_CookPvsNP_stack_program_polytime
import Theorems.hex_87.hex_40.Thm_CookPvsNP_polynomial_absorb
import Theorems.hex_ca.hex_86.Thm_CookPvsNP_stack_program_correct
import Definitions.hex_19.hex_5a.Def_OAILP_QF_BitStackUnary
import Theorems.hex_97.hex_e6.Thm_CookPvsNP_tm_compose_poly_witness
import Definitions.hex_4d.hex_02.Def_OAILP_QF_BitStackDivision
import Definitions.hex_31.hex_f2.Def_ConstrSOSP_encCircuit
import Definitions.hex_ba.hex_60.Def_ConstrSOSP_Circuit_app
import Definitions.hex_4e.hex_d1.Def_ConstrSOSP_Circuit_WF
import Definitions.hex_ef.hex_69.Def_CardinalMatching_encRatMatrix
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_72.hex_c8.Def_QAlgorithms_ClassicalRationalEncoding
import Definitions.hex_c0.hex_a9.Def_ConstrSOSP_Iter
import Definitions.hex_c9.hex_6d.Def_ConstrSOSP_InteriorSospBox
import Definitions.hex_74.hex_d6.Def_ConstrSOSP_encInst
import Definitions.hex_fc.hex_6c.Def_ConstrSOSP_Evals
import Definitions.hex_b8.hex_d0.Def_ConstrSOSP_gridN
import Definitions.hex_2f.hex_fe.Def_ConstrSOSP_epsF
import Definitions.hex_1d.hex_61.Def_ConstrSOSP_sqrtEpsF
import Definitions.hex_d1.hex_5b.Def_ConstrSOSP_Poly
import Definitions.hex_06.hex_b8.Def_ConstrSOSP_boxA
import Definitions.hex_d5.hex_07.Def_ConstrSOSP_boxB
import Definitions.hex_8e.hex_fe.Def_ConstrSOSP_RunOut
import Definitions.hex_86.hex_6b.Def_ConstrSOSP_InGroupXCell
import Definitions.hex_fb.hex_b7.Def_ConstrSOSP_NoViolation
import Theorems.hex_68.hex_11.Thm_ConstrSOSP_frame_regularity
import Theorems.hex_13.hex_1e.Thm_ConstrSOSP_frame_kkt_margin
import Definitions.hex_1d.hex_27.Def_ConstrSOSP_ValidBox
import Theorems.hex_7e.hex_ad.Thm_ConstrSOSP_frame_polytime
import Theorems.hex_c4.hex_73.Thm_ConstrSOSP_frame_sosp_groupX

section
section
namespace ConstrSOSP.CookStack
open OAI.ExactQuantumFactoring.BitStackProgram CookPvsNP

variable {K : Type} [DecidableEq K]

def keep : StackProg K Bool := .act (fun _ _ => .keep)
def push (k : K) (b : Bool) : StackProg K Bool := .act (fun _ j => if j=k then .push b else .keep)
def pop (k : K) : StackProg K Bool := .act (fun _ j => if j=k then .pop else .keep)
def nonempty (k : K) (top : K → Option Bool) := (top k).isSome
def bit (k : K) (top : K → Option Bool) := (top k).getD false

def consume (k : K) (f t : StackProg K Bool) : StackProg K Bool :=
  .branch (bit k) (.seq (pop k) t) (.seq (pop k) f)

def compile : Program K → StackProg K Bool
  | .skip => keep
  | .push k b => push k b
  | .seq p q => .seq (compile p) (compile q)
  | .cases k n f t => .branch (nonempty k) (consume k (compile f) (compile t)) (compile n)
  | .loop k f t => .loop (nonempty k) (consume k (compile f) (compile t))

theorem run_keep (s : Store K) : keep.Exec s s 1 := by
  exact StackProg.Exec.act _ _

theorem act_of (g : (K → Option Bool) → K → StackAct Bool) (s t : Store K)
    (h : StackProg.applyAct g s = t) : (StackProg.act g).Exec s t 1 := by
  cases h
  exact .act _ _

theorem run_push (s : Store K) (k : K) (b : Bool) :
    (push k b).Exec s (Function.update s k (b :: s k)) 1 := by
  apply act_of
  funext j
  by_cases e : j=k <;> simp [StackProg.applyAct, e, StackAct.apply, Function.update]

theorem run_pop (s : Store K) (k : K) :
    (pop k).Exec s (Function.update s k (s k).tail) 1 := by
  apply act_of
  funext j
  by_cases e : j=k <;> simp [StackProg.applyAct, e, StackAct.apply, Function.update]

private theorem consumed {s t : Store K} {k : K} {f tr : StackProg K Bool} {b : Bool}
    {xs : List Bool} {n : ℕ} (head : s k=b::xs)
    (hb : (if b then tr else f).Exec (Function.update s k xs) t n) :
    (consume k f tr).Exec s t (1+(1+1+n)) := by
  have hp : (pop k).Exec s (Function.update s k xs) 1 := by simpa [head] using run_pop s k
  cases b
  · apply StackProg.Exec.branchFalse (by simp [bit,head])
    exact .seq hp hb
  · apply StackProg.Exec.branchTrue (by simp [bit,head])
    exact .seq hp hb

theorem compile_runs {p : Program K} {s t : Store K} {n : ℕ} (hr : Runs p s t n) :
    ∃ m, m+1 ≤ 6*n ∧ (compile p).Exec s t m := by
  induction hr with
  | skip s => exact ⟨1,by decide,run_keep s⟩
  | push s a b => exact ⟨1,by decide,run_push s a b⟩
  | seq hp hq ip iq =>
    obtain ⟨u,hu,hp'⟩ := ip
    obtain ⟨v,hv,hq'⟩ := iq
    exact ⟨u+1+v,by omega,.seq hp' hq'⟩
  | cases_nil head _ ih =>
    obtain ⟨u,hu,h⟩ := ih
    exact ⟨1+u,by omega,.branchFalse (by simp [nonempty,head]) h⟩
  | cases_false head _ ih =>
    obtain ⟨u,hu,h⟩ := ih
    exact ⟨1+(1+(1+1+u)),by omega,.branchTrue (by simp [nonempty,head]) (consumed head h)⟩
  | cases_true head _ ih =>
    obtain ⟨u,hu,h⟩ := ih
    exact ⟨1+(1+(1+1+u)),by omega,.branchTrue (by simp [nonempty,head]) (consumed head h)⟩
  | loop_nil head => exact ⟨1,by decide,.loopFalse (by simp [nonempty,head])⟩
  | loop_false head _ _ ip iq =>
    obtain ⟨u,hu,hp'⟩ := ip
    obtain ⟨v,hv,hq'⟩ := iq
    exact ⟨1+(1+(1+1+u))+1+v,by omega,.loopTrue (by simp [nonempty,head]) (consumed head hp') hq'⟩
  | loop_true head _ _ ip iq =>
    obtain ⟨u,hu,hp'⟩ := ip
    obtain ⟨v,hv,hq'⟩ := iq
    exact ⟨1+(1+(1+1+u))+1+v,by omega,.loopTrue (by simp [nonempty,head]) (consumed head hp') hq'⟩

theorem boundPoly (p : Polynomial ℕ) : ∃ A d : ℕ, ∀ n, p.eval n ≤ A*(n+1)^d := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,i,ha⟩ := hp
    obtain ⟨b,j,hb⟩ := hq
    refine ⟨a+b,max i j,fun n => ?_⟩
    rw [Polynomial.eval_add, add_mul]
    exact add_le_add ((ha n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left _ _))))
      ((hb n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _))))
  | monomial m c =>
    exact ⟨c,m,fun n => by simp only [Polynomial.eval_monomial]; gcongr; omega⟩

theorem poly_of_total {f : List Bool → List Bool} (p : Procedure id id f) :
    PolyTimeComputable f := by
  obtain ⟨A,d,hb⟩ := boundPoly p.bound
  obtain ⟨k,hk⟩ := polynomial_absorb (6*A) d 0
  apply stack_program_polytime (compile p.program) p.input p.output f k
  intro w
  obtain ⟨c,hc,h⟩ := p.runs w
  obtain ⟨m,hm,he⟩ := compile_runs h
  refine ⟨singletonStore p.output (f w),m,?_,?_,by simp [singletonStore]⟩
  · have hcp : c ≤ A*(w.length+1)^d := hc.trans (hb w.length)
    have := Nat.mul_le_mul_left 6 hcp
    have ht := hk w.length
    rw [Nat.mul_assoc] at ht
    omega
  · convert he using 1 <;> first | rfl | (funext j; by_cases hj : j=p.input <;> simp [singletonStore, Function.update, hj])

end ConstrSOSP.CookStack
end

section
namespace ConstrSOSP.CookClock
open CookPvsNP
open OAI.ExactQuantumFactoring.BitStackProgram

variable {K Q : Type} [DecidableEq K] [DecidableEq Q]

abbrev Register (K Q : Type) := K ⊕ (Q ⊕ Unit)

def fuel : Register K Q := .inr (.inr ())
def marker (q : Q) : Register K Q := .inr (.inl q)

def initial (ki : K) (xs : List Bool) (n : ℕ) : Register K Q → List Bool
  | .inl j => if j=ki then xs else []
  | .inr (.inl _) => []
  | .inr (.inr _) => List.replicate n true

def packed (c : StackCfg K Bool Q) (n : ℕ) : Register K Q → List Bool
  | .inl j => c.store j
  | .inr (.inl q) => if q=c.state then [true] else []
  | .inr (.inr _) => List.replicate n true

noncomputable def stateOf (M : StackMachine K Bool Q) (top : Register K Q → Option Bool) : Q :=
  open Classical in if h : ∃ q, top (marker q) = some true then Classical.choose h else M.initial

private theorem stateOf_packed (M : StackMachine K Bool Q) (c : StackCfg K Bool Q) (n : ℕ) :
    stateOf M (fun j => (packed c n j).head?) = c.state := by
  classical
  have h : ∃ q, ((packed c n (marker q)).head?) = some true :=
    ⟨c.state, by simp [packed,marker]⟩
  simp only [stateOf, dif_pos h]
  have recover (q : Q) (hq : (packed c n (marker q)).head? = some true) : q = c.state := by
    by_contra hn
    simp [packed,marker,hn] at hq
  exact recover _ (Classical.choose_spec h)

def splitInput : List Bool → ℕ × List Bool
  | [] => (0,[])
  | false :: xs => (0,xs)
  | true :: xs => let (n,r) := splitInput xs; (n+1,r)

theorem split_encoded (n : ℕ) (xs : List Bool) :
    splitInput (List.replicate n true ++ false::xs) = (n,xs) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,splitInput,ih]

theorem split_length (w : List Bool) : (splitInput w).1 ≤ w.length := by
  induction w with
  | nil => simp [splitInput]
  | cons b xs ih => cases b <;> simp [splitInput] <;> omega

def move (ki : K) : StackProg (Register K Q) Bool :=
  .act (fun _ j => if j=.inl ki then .pop else if j=fuel then .push true else .keep)

private theorem move_true (ki : K) (xs : List Bool) (n : ℕ) :
    (move (Q := Q) ki).Exec (initial ki (true::xs) n) (initial ki xs (n+1)) 1 := by
  apply CookStack.act_of
  funext j
  rcases j with j | q | u
  · by_cases h : j=ki <;> simp [StackProg.applyAct,initial,h,fuel,StackAct.apply]
  · simp [StackProg.applyAct,initial,fuel,StackAct.apply]
  · cases u; simp [StackProg.applyAct,initial,fuel,StackAct.apply,List.replicate_succ]

def scan (ki : K) : StackProg (Register K Q) Bool :=
  .loop (fun top => top (.inl ki) == some true) (move ki)

def afterTrue : List Bool → List Bool
  | true::xs => afterTrue xs
  | xs => xs

private theorem scan_exec (ki : K) (w : List Bool) (n : ℕ) :
    (scan (Q := Q) ki).Exec (initial ki w n)
      (initial ki (afterTrue w) (n+(splitInput w).1)) (3*(splitInput w).1+1) := by
  induction w generalizing n with
  | nil => exact .loopFalse (by simp [initial])
  | cons b w ih =>
    cases b
    · exact .loopFalse (by simp [initial])
    · have he := StackProg.Exec.loopTrue (test := fun top => top (.inl ki) == some true)
        (by simp [initial]) (move_true (Q := Q) ki w n) (ih (n+1))
      change (scan ki).Exec (initial ki (true::w) n)
        (initial ki (afterTrue w) (n+((splitInput w).1+1))) (3*((splitInput w).1+1)+1)
      rw [show n+((splitInput w).1+1) = (n+1)+(splitInput w).1 by omega,
        show 3*((splitInput w).1+1)+1 = 1+1+1+(3*(splitInput w).1+1) by omega]
      exact he

def beginSim (M : StackMachine K Bool Q) (ki : K) : StackProg (Register K Q) Bool :=
  .act (fun _ j => if j=.inl ki then .pop else if j=marker M.initial then .push true else .keep)

theorem after_tail (w : List Bool) : (afterTrue w).tail = (splitInput w).2 := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [afterTrue,splitInput,ih]

private theorem begin_exec (M : StackMachine K Bool Q) (ki : K) (xs : List Bool) (n : ℕ) :
    (beginSim M ki).Exec (initial ki xs n)
      (packed (M.init ki xs.tail) n) 1 := by
  apply CookStack.act_of
  funext j
  rcases j with j | q | u
  · by_cases h : j=ki <;> simp [StackProg.applyAct,initial,packed,marker,h,StackAct.apply,StackMachine.init]
  · by_cases h : q=M.initial <;> simp [StackProg.applyAct,initial,packed,marker,h,StackAct.apply,StackMachine.init]
  · cases u; simp [StackProg.applyAct,initial,packed,marker,StackAct.apply,StackMachine.init]

noncomputable def tickAct (M : StackMachine K Bool Q) (top : Register K Q → Option Bool)
    (j : Register K Q) : StackAct Bool :=
  let q := stateOf M top
  let δ := M.next q (fun k => top (.inl k))
  match j with
  | .inl k => if M.done q then .keep else δ.2 k
  | .inr (.inl r) =>
    let next := if M.done q then q else δ.1
    if r=next then (if r=q then .keep else .push true) else .pop
  | .inr (.inr _) => .pop

private theorem tick_exec (M : StackMachine K Bool Q) (c : StackCfg K Bool Q) (n : ℕ) :
    (StackProg.act (tickAct M)).Exec (packed c (n+1)) (packed (M.step c) n) 1 := by
  apply CookStack.act_of
  funext j
  change (tickAct M (fun j => (packed c (n+1) j).head?) j).apply _ = _
  unfold tickAct
  rw [stateOf_packed]
  rcases j with j | r | u
  · by_cases h : M.done c.state <;> simp [StackMachine.step,packed,h,StackAct.apply]
  · let next := if M.done c.state then c.state else (M.next c.state (fun k => (c.store k).head?)).1
    have hn : (M.step c).state = next := by
      by_cases h : M.done c.state <;> simp [next,StackMachine.step,h]
    change (if r=next then (if r=c.state then StackAct.keep else .push true) else .pop).apply
      (if r=c.state then [true] else []) = (if r=(M.step c).state then [true] else [])
    rw [hn]
    split_ifs <;> rfl
  · cases u
    simp [packed, StackAct.apply, List.replicate_succ]

noncomputable def run (M : StackMachine K Bool Q) : StackProg (Register K Q) Bool :=
  .loop (fun top => (top fuel).isSome) (.act (tickAct M))

private theorem run_exec (M : StackMachine K Bool Q) (n : ℕ) (c : StackCfg K Bool Q) :
    (run M).Exec (packed c n) (packed (M.step^[n] c) 0) (3*n+1) := by
  induction n generalizing c with
  | zero => exact .loopFalse (by simp [fuel,packed])
  | succ n ih =>
    have hh := StackProg.Exec.loopTrue (test := fun top => (top fuel).isSome)
      (by simp [packed,fuel,List.replicate_succ]) (tick_exec M c n) (ih (M.step c))
    rw [Function.iterate_succ_apply, show 3*(n+1)+1 = 1+1+1+(3*n+1) by omega]
    exact hh

noncomputable def execute (M : StackMachine K Bool Q) (ki : K) :
    StackProg (Register K Q) Bool := .seq (scan ki) (.seq (beginSim M ki) (run M))

def timedValue (M : StackMachine K Bool Q) (ki ko : K) (w : List Bool) : List Bool :=
  let (n,x) := splitInput w
  (M.step^[n] (M.init ki x)).store ko

theorem timed_poly [Fintype K] [Fintype Q] (M : StackMachine K Bool Q) (ki ko : K) :
    PolyTimeComputable (timedValue M ki ko) := by
  classical
  obtain ⟨k,hk⟩ := polynomial_absorb 6 1 5
  apply stack_program_polytime (execute M ki) (.inl ki) (.inl ko) _ k
  intro w
  let n := (splitInput w).1
  let x := (splitInput w).2
  have h₁ := scan_exec (Q := Q) ki w 0
  have h₂ := begin_exec M ki (afterTrue w) n
  rw [after_tail] at h₂
  have h₃ := run_exec M n (M.init ki x)
  have hstart : initial (Q := Q) ki w 0 = fun j => if j=.inl ki then w else [] := by
    funext j
    rcases j with j | q | u <;> simp [initial]
  rw [hstart, Nat.zero_add] at h₁
  refine ⟨_,_,?_,StackProg.Exec.seq h₁ (.seq h₂ h₃),?_⟩
  · have hl := split_length w
    have := hk w.length
    simp only [pow_one] at this
    dsimp [n]
    omega
  · rfl

end ConstrSOSP.CookClock
end

section
namespace ConstrSOSP.CookProcedure
open CookPvsNP OAI.ExactQuantumFactoring.BitStackProgram

abbrev Word := List Bool

private noncomputable def powClock : (d : ℕ) →
    Procedure (id : Word → Word) unaryCode (fun w => (w.length+1)^d)
  | 0 => (Procedure.constant id unaryCode 1).congrFun (by simp)
  | d+1 =>
    let base := Procedure.unarySuccessor.comp Procedure.length
    (Procedure.unaryMul.comp ((powClock d).pair base)).congrFun (by intro w; simp [pow_succ])

noncomputable def prep (A d : ℕ) : Procedure (id : Word → Word) id
    (fun w => List.replicate (A*(w.length+1)^d) true ++ false::w) :=
  let timed := Procedure.unaryMul.comp ((Procedure.constant id unaryCode A).pair (powClock d))
  let left : Procedure (id : Word → Word) id (fun w => List.replicate (A*(w.length+1)^d) true) :=
    timed.result (by intro w; rfl)
  let right : Procedure (id : Word → Word) id (fun w => false::w) :=
    (Procedure.prepend id [false]).result (by intro w; rfl)
  (Procedure.append.comp (left.pair right)).congrFun (by intro w; rfl)

private theorem compose {f g : Word → Word} (hf : PolyTimeComputable f) (hg : PolyTimeComputable g) :
    PolyTimeComputable (g ∘ f) := by
  obtain ⟨Γ₁,h₁,i₁,o₁,M₁,k₁,hr₁⟩ := hf
  obtain ⟨Γ₂,h₂,i₂,o₂,M₂,k₂,hr₂⟩ := hg
  letI := h₁
  letI := h₂
  exact tm_compose_poly_witness i₁ o₁ M₁ k₁ i₂ o₂ M₂ k₂ f g hr₁ hr₂

private theorem stopped_after {K Q : Type} (M : StackMachine K Bool Q)
    (s : StackCfg K Bool Q) (h : M.done s.state = true) (t : ℕ) :
    M.step^[t] s = s := by
  apply Function.iterate_fixed
  simp [StackMachine.step,h]

/-- Extend a partial-on-encodings procedure to a total Cook polynomial-time function.
The cutoff concerns only arbitrary malformed bit strings. -/
theorem extend {α β : Type} {ea : α → Word} {eb : β → Word} {f : α → β} (P : Procedure ea eb f) :
    ∃ F : Word → Word, PolyTimeComputable F ∧ ∀ a, F (ea a) = eb (f a) := by
  classical
  let prog := CookStack.compile P.program
  let M := prog.machine
  obtain ⟨A,d,hb⟩ := CookStack.boundPoly P.bound
  let time := fun w : Word => (6*A)*(w.length+1)^d
  let init := fun w : Word => List.replicate (time w) true ++ false::w
  let val := CookClock.timedValue M P.input P.output
  refine ⟨val ∘ init,
    compose (CookStack.poly_of_total (prep (6*A) d)) (CookClock.timed_poly M P.input P.output),?_⟩
  intro a
  obtain ⟨c,hc,h⟩ := P.runs a
  obtain ⟨m,hm,hh⟩ := CookStack.compile_runs h
  obtain ⟨l,hl,hr⟩ := stack_program_correct hh
  have hin : M.init P.input (ea a) = ⟨prog.entry,singletonStore P.input (ea a)⟩ := by
    unfold StackMachine.init
    congr 1
    funext j
    by_cases e : j=P.input <;> simp [StackMachine.init, singletonStore, Function.update, e]
  have htime : m ≤ time (ea a) := by
    have := Nat.mul_le_mul_left 6 (hc.trans (hb (ea a).length))
    dsimp [time]; rw [Nat.mul_assoc]; omega
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le htime
  change CookClock.timedValue M P.input P.output (List.replicate (time (ea a)) true ++ false::ea a) = _
  unfold CookClock.timedValue
  rw [CookClock.split_encoded]
  change (M.step^[time (ea a)] (M.init P.input (ea a))).store P.output = _
  rw [ht, add_comm, Function.iterate_add_apply, hin, hr, stopped_after M ⟨l,singletonStore P.output (eb (f a))⟩ hl t]
  simp [singletonStore]

end ConstrSOSP.CookProcedure
end

section
open OAI.ExactQuantumFactoring.BitStackProgram
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure
open QAlgorithms.LocalHamiltonian
namespace ConstrSOSP.CircuitEngine
abbrev Word := List Bool
abbrev W := (id : Word → Word)
abbrev NW := prodCode Nat.bits W
abbrev WW := prodCode W W

def scanStep (s : Word × Word) : Word × Word :=
  if s.1.headD false then (s.1.tail.tail,s.1.tail.headD false :: s.2) else s

noncomputable def scanP : Procedure WW WW scanStep := by
  let raw := first W W
  let rev := second W W
  let rem := tail.comp raw
  let body := (tail.comp rem).pair (cons.comp ((head.comp rem).pair rev))
  exact conditional (head.comp raw) body (identity WW)

theorem scan_growth (s : Word × Word) : (WW (scanStep s)).length ≤ (WW s).length+1 := by
  unfold scanStep
  split
  · simp only [prodCode, pairBits_length, id_eq, List.length_tail, List.length_cons]
    omega
  · omega

def readNat (w : Word) : ℕ × Word :=
  let st := scanStep^[w.length] (w,[])
  (binaryValue st.2.reverse,st.1.tail.tail)

noncomputable def readNatP : Procedure W NW readNat := by
  let start := length.pair ((identity W).pair (constant W W []))
  let run := (scanP.iterateLinear 1 scan_growth).comp start
  exact ((normalize.comp (reverse.comp (second W W))).pair
    (tail.comp (tail.comp (first W W)))).comp run

private theorem scan_complete (w suffix acc : Word) (k : ℕ) (hk : w.length ≤ k) :
    scanStep^[k] (w.flatMap (fun b => [true,b]) ++ [false,false] ++ suffix,acc) =
      (false::false::suffix,w.reverse++acc) := by
  induction w generalizing k acc with
  | nil =>
    simp only [List.flatMap_nil, List.nil_append, List.cons_append, List.reverse_nil]
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply]; exact ih (by simp)
  | cons b w ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [Function.iterate_succ_apply]
      change scanStep^[k] (w.flatMap (fun b => [true,b]) ++ [false,false] ++ suffix,b::acc) = _
      rw [ih (b::acc) k (by simpa using hk)]
      simp

@[simp] theorem readNat_enc (n : ℕ) (t : Word) : readNat (encBin n ++ t) = (n,t) := by
  unfold readNat encBin
  rw [scan_complete n.bits t [] _ (by
    have hb : n.bits.length ≤ (n.bits.flatMap (fun b => [true,b])).length := by
      generalize n.bits = w
      induction w with
      | nil => simp
      | cons b w ih => simp at *; omega
    simp; omega)]
  simp [binaryValue_bits]

def downStep (s : ℕ × Word) : ℕ × Word :=
  if s.1=0 then s else (s.1-1,true::s.2)

noncomputable def downP : Procedure NW NW downStep := by
  let k := first Nat.bits W
  let w := second Nat.bits W
  let dec := binarySub.comp (k.pair (constant NW Nat.bits 1))
  let nxt := dec.pair (((prepend W [true]).result (ec:=W) (h:=fun a : Word => true::a) (by intro a;rfl)).comp w)
  exact (conditional (binaryZero.comp k) (identity NW) nxt).congrFun (by
    intro p; by_cases h : p.1=0 <;> simp [h,downStep])

theorem down_growth (s : ℕ × Word) : (NW (downStep s)).length ≤ (NW s).length + 1 := by
  unfold downStep
  split
  · omega
  · simp only [prodCode,pairBits_length,id_eq,List.length_cons,Nat.size_eq_bits_len]
    have h := Nat.size_le_size (Nat.sub_le s.1 1)
    omega

theorem down_iter (k n : ℕ) (s : Word) :
    downStep^[k] (n,s) = (n-k,List.replicate (min k n) true ++ s) := by
  induction k generalizing n s with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases n with
    | zero => simpa [downStep] using ih 0 s
    | succ n =>
      simp only [downStep, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [ih]
      congr 1 <;> simp [List.replicate_succ',List.append_assoc]

noncomputable def truncatedUnary : Procedure NW unaryCode (fun s => min s.2.length s.1) := by
  let k := first Nat.bits W
  let clock := length.comp (second Nat.bits W)
  let init := k.pair (constant NW W [])
  let run := ((downP.iterateLinear 1 down_growth).comp (clock.pair init))
  exact ((second Nat.bits W).comp run).result (by intro s; simp [down_iter,unaryCode,Function.comp_def])

theorem iterate_tails (k : ℕ) (w : Word) : List.tail^[k] w = w.drop k := by
  induction k generalizing w with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply,ih]
    cases w <;> simp

noncomputable def wire : Procedure NW boolCode (fun s => s.2.getD s.1 false) := by
  let w := second Nat.bits W
  let dropper := tail.iterateLinear 0 (by intro a; simp)
  let run := dropper.comp (truncatedUnary.pair w)
  exact (head.comp run).congrFun (by
    intro s
    change (List.tail^[min s.2.length s.1] s.2).headD false = _
    rw [iterate_tails]
    by_cases h : s.2.length ≤ s.1
    · rw [min_eq_left h,List.drop_length]
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
    · rw [min_eq_right (by omega)]
      rw [List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD])

end ConstrSOSP.CircuitEngine





open OAI.ExactQuantumFactoring.BitStackProgram
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure
open QAlgorithms.LocalHamiltonian
namespace ConstrSOSP.CircuitEngine

private def padStep (s : Word × Word) : Word × Word := (s.1.tail,s.1.headD false :: s.2)
private noncomputable def padStepP : Procedure WW WW padStep :=
  (tail.comp (first W W)).pair (cons.comp ((head.comp (first W W)).pair (second W W)))

private def padded (n : ℕ) (w : Word) : Word := List.ofFn (fun i : Fin n => w.getD i false)

private theorem padded_succ (n : ℕ) (w : Word) :
    padded (n+1) w = w.headD false :: padded n w.tail := by
  rw [padded,List.ofFn_succ]
  congr 1
  · cases w <;> rfl
  · congr 1
    funext i
    cases w <;> simp [List.getD_eq_getElem?_getD]

private theorem pad_iter (n : ℕ) (w acc : Word) :
    padStep^[n] (w,acc) = (w.drop n,(padded n w).reverse ++ acc) := by
  induction n generalizing w acc with
  | zero => simp [padded]
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    change padStep^[n] (w.tail,w.headD false :: acc) = _
    rw [ih,padded_succ]
    cases w <;> simp

noncomputable def pads : Procedure (prodCode unaryCode W) W (fun s => padded s.1 s.2) := by
  let n := first unaryCode W
  let w := second unaryCode W
  let s := n.pair (w.pair (constant _ W []))
  let run := (padStepP.iterateLinear 1 (by intro x; simp [padStep,prodCode,pairBits_length]; omega)).comp s
  exact ((reverse.comp (second W W)).comp run).congrFun (by
    intro x; change (((padStep^[x.1]) (x.2,[])).2).reverse = _
    simp [pad_iter])

theorem padded_bits (n v : ℕ) : padded n (v-1).bits = nodeBits n v := by
  unfold padded nodeBits
  congr 1
  funext i
  rw [Nat.testBit_eq_inth]
  exact List.getD_default_eq_getI (l := (v-1).bits) (n:=i.val)

private theorem readNat_short (w : Word) : (readNat w).2.length ≤ w.length := by
  have inv (k : ℕ) (s : Word × Word) : ((scanStep^[k]) s).1.length ≤ s.1.length := by
    induction k generalizing s with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      refine (ih _).trans ?_
      unfold scanStep; split <;> simp <;> omega
  have h : ((scanStep^[w.length]) (w,[])).1.length ≤ w.length := inv w.length (w,[])
  simp only [readNat,List.length_tail]
  omega

def gateEffect (g : Gate) (w : Word) : Bool :=
  match g with
  | .andG i j => w.getD i false && w.getD j false
  | .orG i j => w.getD i false || w.getD j false
  | .notG i => !(w.getD i false)

def gateStep (s : Word × Word) : Word × Word :=
  let h := s.1.headD false
  let k := s.1.tail.headD false
  let f := readNat s.1.tail.tail
  let g := readNat f.2
  let x := s.2.getD f.1 false
  let y := s.2.getD g.1 false
  (if h then f.2 else g.2, s.2 ++ [if h then !x else if k then x || y else x && y])

private noncomputable def singletonP : Procedure boolCode W (fun b => [b]) :=
  (identity boolCode).result (by intro b;rfl)

noncomputable def gateP : Procedure WW WW gateStep := by
  let raw := first W W
  let wires := second W W
  let tl := tail.comp raw
  let isNot := head.comp raw
  let isOr := head.comp tl
  let f := readNatP.comp (tail.comp tl)
  let top := first Nat.bits W
  let rest := second Nat.bits W
  let fRest := rest.comp f
  let g := readNatP.comp fRest
  let l := wire.comp ((top.comp f).pair wires)
  let r := wire.comp ((top.comp g).pair wires)
  let both := l.pair r
  let op := conditional isNot (boolNot.comp l)
    (conditional isOr (boolOr.comp both) (boolAnd.comp both))
  let rem := conditional isNot fRest (rest.comp g)
  exact rem.pair (append.comp (wires.pair (singletonP.comp op)))

@[simp] theorem gateStep_ok (g : Gate) (t w : Word) :
    gateStep (encGate g ++ t,w) = (t,w++[gateEffect g w]) := by
  cases g <;> simp [gateStep,gateEffect,encGate,List.append_assoc]

theorem gateGrowth (s : Word × Word) : (WW (gateStep s)).length ≤ (WW s).length+1 := by
  have h0 := readNat_short s.1.tail.tail
  have h1 := readNat_short (readNat s.1.tail.tail).2
  simp only [gateStep,prodCode,pairBits_length,id_eq,List.length_append,List.length_cons,List.length_nil]
  split <;> simp only [List.length_tail] at * <;> omega

theorem gates_iter (gs : List Gate) (t w : Word) :
    gateStep^[gs.length] (gs.flatMap encGate ++ t,w) =
      (t,gs.foldl (fun u k => u++[gateEffect k u]) w) := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    simp only [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons, List.append_assoc,
      gateStep_ok, List.foldl_cons,ih]

abbrev OW := prodCode W WW

def outStep (s : Word × Word × Word) : Word × Word × Word :=
  let q := readNat s.1
  (q.2,s.2.1,s.2.1.getD q.1 false :: s.2.2)

noncomputable def outP : Procedure OW OW outStep := by
  let q := readNatP.comp (first W WW)
  let wr := second W WW
  let ws := (first W W).comp wr
  let out := (second W W).comp wr
  let val := wire.comp (((first Nat.bits W).comp q).pair ws)
  exact ((second Nat.bits W).comp q).pair (ws.pair (cons.comp (val.pair out)))

theorem outGrowth (s : Word × Word × Word) : (OW (outStep s)).length ≤ (OW s).length+1 := by
  have h := readNat_short s.1
  simp only [outStep,prodCode,pairBits_length,id_eq,List.length_cons]
  omega

theorem outs_iter (os : List ℕ) (t w a : Word) :
    outStep^[os.length] (os.flatMap encBin ++ t,w,a) =
      (t,w,(os.map (fun i => w.getD i false)).reverse++a) := by
  induction os generalizing a with
  | nil => simp
  | cons o os ih =>
    simp only [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons,List.append_assoc]
    change outStep^[os.length] ((readNat (encBin o ++ (os.flatMap encBin ++ t))).2,w,
      w.getD (readNat (encBin o ++ (os.flatMap encBin ++ t))).1 false :: a) = _
    rw [readNat_enc,ih]
    simp

end ConstrSOSP.CircuitEngine


open OAI.ExactQuantumFactoring.BitStackProgram
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure
open QAlgorithms.LocalHamiltonian
namespace ConstrSOSP.CircuitEngine
abbrev CN := prodCode W Nat.bits
abbrev Good := { C : Circuit // C.WF }
abbrev circuitCode (c : Good) := encCircuit c.val

def driver (s : Word × ℕ) : Word × ℕ :=
  let k := readNat s.1
  let g := readNat k.2
  let w := padded (min s.1.length k.1) (s.2-1).bits
  let mid := gateStep^[min s.1.length g.1] (g.2,w)
  let o := readNat mid.1
  let res := outStep^[min s.1.length o.1] (o.2,mid.2,[])
  (res.1,(binaryValue res.2.2.reverse).succ)

noncomputable def driverP : Procedure CN CN driver := by
  let w := first W Nat.bits
  let v := second W Nat.bits
  let topN := first Nat.bits W
  let rest := second Nat.bits W
  let n := readNatP.comp w
  let g := readNatP.comp (rest.comp n)
  let sn := truncatedUnary.comp ((topN.comp n).pair w)
  let sg := truncatedUnary.comp ((topN.comp g).pair w)
  let predv := binarySub.comp (v.pair (constant CN Nat.bits 1))
  let predBits : Procedure CN W (fun p => (p.2-1).bits) := predv.result (by intro p;rfl)
  let wires := pads.comp (sn.pair predBits)
  let mid := (gateP.iterateLinear 1 gateGrowth).comp (sg.pair ((rest.comp g).pair wires))
  let o := readNatP.comp ((first W W).comp mid)
  let so := truncatedUnary.comp ((topN.comp o).pair w)
  let init := (rest.comp o).pair (((second W W).comp mid).pair (constant CN W []))
  let res := (outP.iterateLinear 1 outGrowth).comp (so.pair init)
  let out := (second W W).comp ((second W WW).comp res)
  exact ((first W WW).comp res).pair (successor.comp (normalize.comp (reverse.comp out)))

private theorem length_flat {α : Type} (f : α → Word) (hf : ∀ a, 1 ≤ (f a).length) (xs : List α) :
    xs.length ≤ (xs.flatMap f).length := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.length_cons,List.flatMap_cons,List.length_append]; have := hf a; omega

theorem wire_limits (C : Good) (t : Word) :
    C.val.n ≤ (encCircuit C.val++t).length ∧
    C.val.gates.length ≤ (encCircuit C.val++t).length ∧
    C.val.outs.length ≤ (encCircuit C.val++t).length := by
  have hn := C.property.2.1
  have ho := length_flat encBin (fun n => by simp [encBin]) C.val.outs
  have hg := length_flat encGate (fun g => by cases g <;> simp [encGate]) C.val.gates
  simp only [encCircuit, List.length_append]; omega

private theorem val_node (w : Word) : (binaryValue w).succ = nodeOf w := by
  unfold nodeOf
  suffices h : binaryValue w = w.foldr (fun b acc => (if b then 1 else 0)+2*acc) 0 by omega
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [binaryValue,ih]

theorem driver_correct (C : Good) (t : Word) (v : ℕ) :
    driver (encCircuit C.val ++ t,v) = (t,C.val.app v) := by
  let T := (encCircuit C.val++t).length
  obtain ⟨hn,hg,ho⟩ := wire_limits C t
  change C.val.n ≤ T at hn
  change C.val.gates.length ≤ T at hg
  change C.val.outs.length ≤ T at ho
  unfold driver
  change (let k := readNat (encCircuit C.val++t); let g := readNat k.2
          let w := padded (min T k.1) (v-1).bits
          let m := gateStep^[min T g.1] (g.2,w)
          let o := readNat m.1
          let r := outStep^[min T o.1] (o.2,m.2,[])
          (r.1,(binaryValue r.2.2.reverse).succ)) = _
  simp only [encCircuit,List.append_assoc,readNat_enc,min_eq_right hn,min_eq_right hg,
    min_eq_right ho,gates_iter,outs_iter,List.append_nil,List.reverse_reverse,padded_bits,val_node]
  rfl

noncomputable def appP : Procedure (prodCode circuitCode Nat.bits) Nat.bits
    (fun x => x.1.val.app x.2) := by
  let p := ((second W Nat.bits).comp driverP).precompose (fun x : Good × ℕ => (encCircuit x.1.val,x.2))
  apply p.congrFun
  intro x
  exact congrArg Prod.snd (by simpa using driver_correct x.1 [] x.2)

private theorem iterDouble (k : ℕ) : (fun x : ℕ => 2*x)^[k] 1 = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,pow_succ]; omega

private theorem pow_sem (c : Good) :
    (fun x : ℕ => 2*x)^[min (encCircuit c.val).length (readNat (encCircuit c.val)).1] 1 = 2^c.val.n := by
  have hn := (wire_limits c []).1
  simp only [List.append_nil] at hn
  have hr : (readNat (encCircuit c.val)).1 = c.val.n := by
    simp only [encCircuit,List.append_assoc,readNat_enc]
  rw [hr,min_eq_right hn,iterDouble]

attribute [local irreducible] readNat encCircuit driver in
noncomputable def powP : Procedure circuitCode Nat.bits (fun c => 2^c.val.n) := by
  let w := (identity W).precompose circuitCode
  let n := (first Nat.bits W).comp (readNatP.comp w)
  let clock := truncatedUnary.comp (n.pair w)
  let run := (double.iterateLinear 1 double_bits_length).comp (clock.pair (constant circuitCode Nat.bits 1))
  apply run.congrFun
  intro c
  dsimp only [Function.comp_apply,id_eq]
  exact pow_sem c

abbrev front (s : Good × Word) := encCircuit s.1.val ++ s.2

private theorem prefix_sem (p : Good × Word) :
    prodCode W W ((List.tail^[(driver (front p,1)).1.length] (front p).reverse).reverse,
      (driver (front p,1)).1) = prodCode circuitCode W p := by
  change prodCode W W ((List.tail^[(driver (encCircuit p.1.val++p.2,1)).1.length]
    (encCircuit p.1.val++p.2).reverse).reverse, (driver (encCircuit p.1.val++p.2,1)).1) = _
  simp only [driver_correct,iterate_tails,List.reverse_append]
  simp [prodCode,circuitCode]

attribute [local irreducible] readNat encCircuit driver in
noncomputable def splitP : Procedure front (prodCode circuitCode W) id := by
  let source := (identity W).precompose front
  let run := driverP.comp (source.pair (constant front Nat.bits 1))
  let suffix := (first W Nat.bits).comp run
  let dropper := tail.iterateLinear 0 (by intro a; simp)
  let prefix' := reverse.comp (dropper.comp ((length.comp suffix).pair (reverse.comp source)))
  apply (prefix'.pair suffix).result
  intro c
  dsimp only [Function.comp_apply,id_eq]
  exact prefix_sem c

end ConstrSOSP.CircuitEngine
end
end

section
section
open OAI.ExactQuantumFactoring.BitStackProgram
open Procedure QAlgorithms.LocalHamiltonian CardinalMatching
namespace ConstrSOSP.CookCodec
abbrev Word := List Bool
abbrev W := (id : Word → Word)
abbrev RPair := prodCode ratCode ratCode
abbrev Args := CircuitEngine.Good × (ℚ × ℚ)
abbrev packing := prodCode CircuitEngine.circuitCode RPair
def raw (a : Args) := encCircuit a.1.1 ++ encRat a.2.1 ++ encRat a.2.2

noncomputable def putNat : Procedure Nat.bits W encBin := by
  let firstWord : Procedure Nat.bits W (fun n => quoteBits (Nat.bits n)) :=
    (quote Nat.bits).result (by intro n; rfl)
  apply (append.comp (firstWord.pair (constant Nat.bits W [false]))).congrFun
  intro n
  simp [Function.comp_apply,quoteBits,encBin]

noncomputable def putInt : Procedure intCode W encInt := by
  let sign : Procedure intCode W (fun n => [decide (n<0)]) := intSign.result (by intro n; rfl)
  apply (append.comp (sign.pair (putNat.comp intAbs))).congrFun
  intro n
  by_cases h : n<0 <;> simp [encInt,h,Function.comp_apply]

noncomputable def putRat : Procedure ratCode W encRat :=
  append.comp ((putInt.comp ratNum).pair (putNat.comp ratDen))

def readRat (w : Word) : ℚ × Word :=
  let a := CircuitEngine.readNat w.tail
  let d := CircuitEngine.readNat a.2
  (mkRat (intOfSign (w.headD false,a.1)) d.1,d.2)

noncomputable def readRatP : Procedure W (prodCode ratCode W) readRat := by
  let a := CircuitEngine.readNatP.comp tail
  let d := CircuitEngine.readNatP.comp ((second Nat.bits W).comp a)
  let z := signedInt.comp (head.pair ((first Nat.bits W).comp a))
  let q := makeRat.comp (z.pair ((first Nat.bits W).comp d))
  exact q.pair ((second Nat.bits W).comp d)

@[simp] theorem readRat_enc (q : ℚ) (w : Word) : readRat (encRat q ++ w) = (q,w) := by
  have h : encRat q ++ w = decide (q.num<0) :: (encBin q.num.natAbs ++ (encBin q.den ++ w)) := by
    by_cases h : q.num<0 <;> simp [encRat,encInt,h,List.append_assoc]
  rw [h]
  simp only [readRat,List.tail_cons,CircuitEngine.readNat_enc,List.headD_cons]
  change (mkRat (intOfSign (intData q.num)) q.den,w) = _
  simp [intOfSign_data]

noncomputable def unpack : Procedure raw packing id := by
  let as := fun a : Args => (a.1,encRat a.2.1 ++ encRat a.2.2)
  let parts := (CircuitEngine.splitP.precompose as).congrEncoding (ec:=raw)
    (by intro a; simp [as,raw,CircuitEngine.front,List.append_assoc]) (by intro b; rfl)
  let c := (first CircuitEngine.circuitCode W).comp parts
  let w := (second CircuitEngine.circuitCode W).comp parts
  let x := readRatP.comp w
  let y := readRatP.comp ((second ratCode W).comp x)
  apply (c.pair (((first ratCode W).comp x).pair ((first ratCode W).comp y))).congrFun
  intro a
  change (a.1, (readRat (encRat a.2.1 ++ encRat a.2.2)).1,
    (readRat (readRat (encRat a.2.1 ++ encRat a.2.2)).2).1) = _
  simp only [readRat_enc]
  rw [← List.append_nil (encRat a.2.2),readRat_enc]
  rfl

variable {α : Type} {ea : α → Word}


private theorem finlist : List.finRange 2 = [0,1] := rfl

theorem putVector {v : α → Fin 2 → ℚ} (p : ∀ i, Nonempty (Procedure ea ratCode (fun a => v a i))) :
    Nonempty (Procedure ea W (fun a => encRatVec 2 (v a))) := by
  obtain ⟨x⟩ := p 0
  obtain ⟨y⟩ := p 1
  let xy := append.comp ((putRat.comp x).pair (putRat.comp y))
  refine ⟨(append.comp ((constant ea W (encBin 2)).pair xy)).congrFun ?_⟩
  intro a
  simp [encRatVec,finlist,Function.comp_apply]

theorem putMatrix {v : α → Fin 2 → Fin 2 → ℚ}
    (p : ∀ i j, Nonempty (Procedure ea ratCode (fun a => v a i j))) :
    Nonempty (Procedure ea W (fun a => encRatMatrix 2 (v a))) := by
  have rows (i : Fin 2) : Nonempty (Procedure ea W (fun a => encRat (v a i 0) ++ encRat (v a i 1))) := by
    obtain ⟨x⟩ := p i 0
    obtain ⟨y⟩ := p i 1
    exact ⟨append.comp ((putRat.comp x).pair (putRat.comp y))⟩
  obtain ⟨x⟩ := rows 0
  obtain ⟨y⟩ := rows 1
  let xy := append.comp (x.pair y)
  refine ⟨(append.comp ((constant ea W (encBin 2)).pair xy)).congrFun ?_⟩
  intro a
  simp [encRatMatrix,finlist,Function.comp_apply]
end ConstrSOSP.CookCodec
end
end

section
open OAI.ExactQuantumFactoring.BitStackProgram
open Procedure
namespace ConstrSOSP.CookCoords
set_option autoImplicit false
variable {α β : Type} {ea : α → List Bool}
abbrev EncodedMapExists {Input Output : Type} (inputCode : Input → List Bool)
    (outputCode : Output → List Bool) (value : Input → Output) : Prop :=
  Nonempty (OAI.ExactQuantumFactoring.BitStackProgram.Procedure inputCode outputCode value)

noncomputable def floorP : Procedure ratCode intCode Int.floor := by
  let n := ratNum
  let d := ratDen
  let a := intAbs.comp n
  let one := constant ratCode Nat.bits 1
  let q := binaryDiv.comp (a.pair d)
  let p := binaryDiv.comp ((binarySub.comp (a.pair one)).pair d)
  let negative := intNeg.comp (natToInt.comp (binaryAdd.comp (p.pair one)))
  apply (conditional (intSign.comp n) negative (natToInt.comp q)).congrFun
  intro r
  change (if decide (r.num<0) then -(((((r.num.natAbs-1)/r.den)+1:ℕ):ℤ)) else ((r.num.natAbs/r.den:ℕ):ℤ)) = _
  rw [Rat.floor_def']
  have hd := r.den_nz
  generalize r.num = z
  generalize h : r.den = d at *
  cases d with
  | zero => contradiction
  | succ d =>
    cases z with
    | ofNat z => rfl
    | negSucc z =>
      rw [Int.negSucc_ediv_ofNat_succ]
      have hn : Int.negSucc z < 0 := Int.negSucc_lt_zero z
      simp only [hn,decide_true,ite_true,Int.natAbs_negSucc,Nat.succ_sub_one]
      change -((↑(z/(d+1)+1 : ℕ)):ℤ) = Int.negSucc (z/(d+1))
      generalize z/(d+1) = t
      omega

noncomputable def reciprocal : Procedure ratCode ratCode Inv.inv := by
  let n := ratNum
  let d := ratDen
  let num := signedInt.comp ((intSign.comp n).pair d)
  apply (makeRat.comp (num.pair (intAbs.comp n))).congrFun
  intro r
  change mkRat (intOfSign (decide (r.num < 0),r.den)) r.num.natAbs = r⁻¹
  rw [Rat.mkRat_eq_div]
  conv_rhs => rw [← Rat.num_div_den r,inv_div]
  by_cases h : r.num<0
  · have hz : (r.num : ℚ) = -((r.num.natAbs : ℕ) : ℚ) := by
      exact_mod_cast Int.eq_neg_natAbs_of_nonpos h.le
    simp only [intOfSign,h,decide_true,ite_true,Int.cast_neg,Int.cast_natCast]
    rw [hz,div_neg,neg_div]
  · have hz : ((r.num.natAbs : ℕ) : ℚ) = (r.num : ℚ) := by
      have hz : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg (le_of_not_gt h)
      exact (Int.cast_natCast (R:=ℚ) _).symm.trans (congrArg (fun z : ℤ => (z : ℚ)) hz)
    simp only [intOfSign,h,decide_false,Bool.false_eq_true,ite_false,Int.cast_natCast,hz]

theorem constP (eb : β → List Bool) (b : β) : EncodedMapExists ea eb (fun _ => b) := ⟨constant ea eb b⟩
theorem addZ {f g : α → ℤ} (p : EncodedMapExists ea intCode f) (q : EncodedMapExists ea intCode g) : EncodedMapExists ea intCode (fun a => f a + g a) := by
  obtain ⟨p⟩ := p; obtain ⟨q⟩ := q; exact ⟨intAdd.comp (p.pair q)⟩
theorem qZ {f : α → ℤ} (p : EncodedMapExists ea intCode f) : EncodedMapExists ea ratCode (fun a => (f a:ℚ)) := by
  obtain ⟨p⟩ := p; exact ⟨intToRat.comp p⟩
theorem subQ {f g : α → ℚ} (p : EncodedMapExists ea ratCode f) (q : EncodedMapExists ea ratCode g) : EncodedMapExists ea ratCode (fun a => f a - g a) := by
  obtain ⟨p⟩ := p; obtain ⟨q⟩ := q; exact ⟨ratSub.comp (p.pair q)⟩
theorem mulQ {f g : α → ℚ} (p : EncodedMapExists ea ratCode f) (q : EncodedMapExists ea ratCode g) : EncodedMapExists ea ratCode (fun a => f a * g a) := by
  obtain ⟨p⟩ := p; obtain ⟨q⟩ := q; exact ⟨ratMul.comp (p.pair q)⟩
theorem powQ {f : α → ℚ} (p : EncodedMapExists ea ratCode f) (n : ℕ) : EncodedMapExists ea ratCode (fun a => (f a)^n) := by
  induction n with
  | zero => simpa only [pow_zero] using constP (ea:=ea) ratCode 1
  | succ n ih => simpa only [pow_succ] using mulQ ih p
theorem invQ {f : α → ℚ} (p : EncodedMapExists ea ratCode f) : EncodedMapExists ea ratCode (fun a => (f a)⁻¹) := by
  obtain ⟨p⟩ := p; exact ⟨reciprocal.comp p⟩
end ConstrSOSP.CookCoords
end

section
open OAI.ExactQuantumFactoring.BitStackProgram Procedure
namespace ConstrSOSP.CookGridProc
open CookCoords CookCodec
abbrev CE := CircuitEngine.circuitCode
abbrev ArgC := CircuitEngine.Good × (ℤ × ℤ)
abbrev encC := prodCode CE (prodCode intCode intCode)
def circ (a : Args) := a.1.1
noncomputable def circuitP : Procedure packing CE (fun a : Args => a.1) := first CE RPair

def point (a : Args) := ![a.2.1,a.2.2]
noncomputable def gridNat : Procedure packing Nat.bits (fun a => gridN (circ a).n) := by
  let p := CircuitEngine.powP.comp circuitP
  let m := binaryMul.comp ((constant packing Nat.bits 6).pair p)
  exact binaryAdd.comp (m.pair (constant packing Nat.bits 6))

noncomputable def marginNat : Procedure packing Nat.bits (fun a => frameM (circ a).n) :=
  binaryDiv.comp (gridNat.pair (constant packing Nat.bits 8))
noncomputable def scaleNat : Procedure packing Nat.bits (fun a => frameS (circ a).n) :=
  binaryAdd.comp (gridNat.pair (binaryMul.comp ((constant packing Nat.bits 2).pair marginNat)))


end ConstrSOSP.CookGridProc
end

section
namespace ConstrSOSP.CookInput
open QAlgorithms.LocalHamiltonian CardinalMatching

abbrev Word := List Bool
abbrev Parser (α : Type) := Word → Option (α × Word)

def natP : Parser ℕ
  | false :: false :: s => some (0, s)
  | true :: b :: s => (natP s).map fun (n, t) => (Nat.bit b n, t)
  | _ => none

@[simp] theorem natP_enc (n : ℕ) (s : Word) : natP (encBin n ++ s) = some (n, s) := by
  induction n using Nat.binaryRec' with
  | zero => simp [encBin, Nat.zero_bits, natP]
  | bit b n h ih =>
    simp [encBin, Nat.bits_append_bit _ _ h, natP, List.append_assoc] at ih ⊢
    rw [ih]
    exact ⟨n,rfl,rfl⟩

def intP : Parser ℤ
  | b :: s => (natP s).map fun (n,t) => (if b then -(n : ℤ) else (n : ℤ), t)
  | [] => none

@[simp] theorem intP_enc (z : ℤ) (s : Word) : intP (encInt z ++ s) = some (z,s) := by
  cases z with
  | ofNat n =>
    simp [encInt, intP, List.append_assoc, show ¬ (n : ℤ) < 0 by omega]
  | negSucc n =>
    simp [encInt, intP, List.append_assoc]
    omega

def ratP (s : Word) : Option (ℚ × Word) := do
  let (n,s) ← intP s
  let (d,s) ← natP s
  if d = 0 then none else some (Rat.divInt n d, s)

@[simp] theorem ratP_enc (q : ℚ) (s : Word) : ratP (encRat q ++ s) = some (q,s) := by
  simp [encRat, ratP, List.append_assoc, q.den_ne_zero, Rat.num_divInt_den]

end ConstrSOSP.CookInput
end

section
open QAlgorithms.LocalHamiltonian
open ConstrSOSP.CookInput
namespace ConstrSOSP.WireUnique

theorem bin_cancel {n m : ℕ} {s t : Word} (h : encBin n ++ s = encBin m ++ t) : n=m ∧ s=t := by
  have z := congrArg natP h
  simpa using z

theorem rat_cancel {n m : ℚ} {s t : Word} (h : encRat n ++ s = encRat m ++ t) : n=m ∧ s=t := by
  have z := congrArg ratP h
  simpa using z

private theorem unary_cancel {n m : ℕ} {s t : Word}
    (h : List.replicate n true ++ false :: s = List.replicate m true ++ false :: t) : n=m ∧ s=t := by
  induction n generalizing m with
  | zero => cases m <;> simp_all [List.replicate_succ]
  | succ n ih =>
    cases m with
    | zero => simp_all [List.replicate_succ]
    | succ m =>
      have k := ih (m:=m) (by simpa [List.replicate_succ] using h)
      exact ⟨congrArg Nat.succ k.1,k.2⟩

theorem block_cancel {a b s t : Word}
    (h : encBin a.length ++ (a ++ s) = encBin b.length ++ (b ++ t)) : a=b ∧ s=t := by
  obtain ⟨e,h⟩ := bin_cancel h
  have z := congrArg (List.take a.length) h
  have eq : a=b := by simpa [List.take_append_of_le_length, e] using z
  subst b
  exact ⟨rfl, List.append_cancel_left h⟩

theorem inst_inj {a b u v : ℚ} {n m : ℕ} {f g h j k l : Word}
    (e : encInst a b n f g h = encInst u v m j k l) : a=u ∧ b=v ∧ n=m ∧ f=j ∧ g=k ∧ h=l := by
  simp only [encInst,List.append_assoc,List.cons_append,List.nil_append] at e
  obtain ⟨e0,s1⟩ := rat_cancel (n:=a) (m:=u) e
  obtain ⟨e1,s2⟩ := rat_cancel (n:=b) (m:=v) s1
  obtain ⟨e2,s3⟩ := unary_cancel (n:=n) (m:=m) s2
  obtain ⟨e3,s4⟩ := block_cancel (a:=f) (b:=j) s3
  obtain ⟨e4,s5⟩ := block_cancel (a:=g) (b:=k) s4
  obtain ⟨_,e5⟩ := bin_cancel (n:=h.length) (m:=l.length) s5
  exact ⟨e0,e1,e2,e3,e4,e5⟩

private def entry {q g : ℕ} (p : Fin q × Option (Fin g) × CookPvsNP.Move) : Word :=
  encBin p.1.val ++ encBin (match p.2.1 with | none => 0 | some i => i.val+1) ++ [decide (p.2.2 = CookPvsNP.Move.right)]

private theorem entry_cancel {q g : ℕ} {a b : Fin q × Option (Fin g) × CookPvsNP.Move} {s t : Word}
    (h : entry a ++ s = entry b ++ t) : a=b ∧ s=t := by
  obtain ⟨i,o,d⟩ := a
  obtain ⟨j,p,e⟩ := b
  simp only [entry,List.append_assoc,List.cons_append,List.nil_append] at h
  obtain ⟨ij,h⟩ := bin_cancel h
  obtain ⟨op,h⟩ := bin_cancel h
  have : i=j := Fin.ext ij
  subst j
  have : o=p := by
    cases o <;> cases p <;> simp_all [Fin.ext_iff]
  subst p
  cases d <;> cases e <;> simp_all

private theorem flat_cancel {α β : Type} (L : List α) (a b : α → β) (encode : α → β → Word)
    (head : ∀ i u v s t, encode i u ++ s = encode i v ++ t → u=v ∧ s=t) (s t : Word)
    (e : L.flatMap (fun i => encode i (a i)) ++ s = L.flatMap (fun i => encode i (b i)) ++ t) :
    (∀ i ∈ L, a i=b i) ∧ s=t := by
  induction L generalizing s t with
  | nil => simpa using e
  | cons i L ih =>
    simp only [List.flatMap_cons,List.append_assoc] at e
    obtain ⟨hi,h⟩ := head _ _ _ _ _ e
    obtain ⟨rest,ht⟩ := ih _ _ h
    exact ⟨fun j hj => (List.mem_cons.mp hj).elim (fun eq => eq ▸ hi) (rest j),ht⟩

private def row {q g : ℕ} (f : Option (Fin g) → Fin q × Option (Fin g) × CookPvsNP.Move) :=
  (none :: (List.finRange g).map some).flatMap fun c => entry (f c)

private theorem row_cancel {q g : ℕ} {a b : Option (Fin g) → Fin q × Option (Fin g) × CookPvsNP.Move} {s t : Word}
    (h : row a ++ s = row b ++ t) : a=b ∧ s=t := by
  obtain ⟨el,et⟩ := flat_cancel (none :: (List.finRange g).map some) a b (fun _ => entry)
    (fun _ _ _ _ _ => entry_cancel) s t h
  exact ⟨funext (fun i => el i (by cases i <;> simp)),et⟩

theorem mcode_inj : Function.Injective encMCode := by
  rintro ⟨g,q,q0,qa,qr,hq,i0,i1,hi,f⟩ ⟨g',q',q0',qa',qr',hq',i0',i1',hi',f'⟩ e
  simp only [encMCode,List.append_assoc] at e
  obtain ⟨rfl,e⟩ := bin_cancel e
  obtain ⟨rfl,e⟩ := bin_cancel e
  obtain ⟨eq,e⟩ := bin_cancel e
  obtain rfl := Fin.ext eq
  obtain ⟨eq,e⟩ := bin_cancel e
  obtain rfl := Fin.ext eq
  obtain ⟨eq,e⟩ := bin_cancel e
  obtain rfl := Fin.ext eq
  obtain ⟨eq,e⟩ := bin_cancel e
  obtain rfl := Fin.ext eq
  obtain ⟨eq,e⟩ := bin_cancel e
  obtain rfl := Fin.ext eq
  have he : (List.finRange q).flatMap (fun st => row (f st)) ++ [] = (List.finRange q).flatMap (fun st => row (f' st)) ++ [] := by
    simp only [List.append_nil]
    convert e using 1 <;> (
      congr 1
      ext st : 1
      unfold row
      congr 1
      funext c
      unfold entry
      split <;> simp_all [List.append_assoc])
  obtain ⟨el,_⟩ := flat_cancel (List.finRange q) f f' (fun _ => row) (fun _ _ _ _ _ => row_cancel) [] [] he
  have : f=f' := funext fun i => el i (by simp)
  cases this
  rfl

theorem runOut_single {K T : ℕ} {c w r v : Word} (hr : RunOut K T c w r) (hv : RunOut K T c w v) : r=v := by
  obtain ⟨M,rfl,_,hm⟩ := hr
  obtain ⟨N,h,_,hn⟩ := hv
  obtain rfl := mcode_inj h
  exact Option.some.inj (hm.symm.trans hn)
end ConstrSOSP.WireUnique
end

section
namespace ConstrSOSP.WireUnique
open QAlgorithms.LocalHamiltonian CardinalMatching

private theorem rlast {x y : ℚ} (e : encRat x = encRat y) : x=y :=
  (rat_cancel (s:=[]) (t:=[]) (by simpa only [List.append_nil] using e)).1

private theorem vtwo {x y : Fin 2 → ℚ} (e : encRatVec 2 x = encRatVec 2 y) : x=y := by
  have ff : List.finRange 2 = [0,1] := rfl
  simp [encRatVec,ff,List.append_assoc] at e
  obtain ⟨e0,e1⟩ := rat_cancel (n:=x 0) (m:=y 0) e
  ext i; fin_cases i
  · exact e0
  · exact rlast e1

private theorem mtwo {x y : Fin 2 → Fin 2 → ℚ} (e : encRatMatrix 2 x = encRatMatrix 2 y) : x=y := by
  have ff : List.finRange 2 = [0,1] := rfl
  simp [encRatMatrix,ff,List.append_assoc] at e
  obtain ⟨e0,h1⟩ := rat_cancel (n:=x 0 0) (m:=y 0 0) e
  obtain ⟨e1,h2⟩ := rat_cancel (n:=x 0 1) (m:=y 0 1) h1
  obtain ⟨e2,h3⟩ := rat_cancel (n:=x 1 0) (m:=y 1 0) h2
  have e3 := rlast h3
  ext i j; fin_cases i <;> fin_cases j <;> assumption

theorem evals_single {K T : ℕ} {f g h : List Bool} {x : Fin 2 → ℚ} {v v' : ℚ}
    {G G' : Fin 2 → ℚ} {H H' : Fin 2 → Fin 2 → ℚ}
    (a : Evals K T f g h x v G H) (b : Evals K T f g h x v' G' H') :
    v=v' ∧ G=G' ∧ H=H' :=
  ⟨rlast (runOut_single a.1 b.1),vtwo (runOut_single a.2.1 b.2.1),mtwo (runOut_single a.2.2 b.2.2)⟩
end ConstrSOSP.WireUnique
end

section
namespace ConstrSOSP.GroupXPatterns
theorem outputs (C : Circuit) (hC : C.WF) (k : ℕ) : 1 ≤ C.app k ∧ C.app k ≤ 2^C.n := by
  have h (l : List Bool) : l.foldr (fun (b : Bool) (acc : ℕ) => (if b then 1 else 0) + 2*acc) 0 < 2^l.length := by
    induction l with
    | nil => decide
    | cons b l ih => cases b <;> simp only [List.length_cons, pow_succ, List.foldr_cons, Bool.false_eq_true, if_false, if_true, zero_add] <;> omega
  let out := C.eval (nodeBits C.n k)
  have hl : out.length = C.n := by simp [out,Circuit.eval,hC.2.1]
  have hh := h out
  rw [hl] at hh
  unfold Circuit.app nodeOf
  change 1 ≤ 1 + (out.foldr _ 0) ∧ 1 + (out.foldr _ 0) ≤ 2^C.n
  omega
end ConstrSOSP.GroupXPatterns
end

section
open ConstrSOSP

namespace GroupAnswer
private theorem fold_bits (n v : ℕ) (hv : v < 2^n) :
    (List.ofFn (fun i : Fin n => v.testBit i)).foldr (fun (b : Bool) (acc : ℕ) => (if b then 1 else 0)+2*acc) 0 = v := by
  induction n generalizing v with
  | zero =>
    have hv0 : v=0 := by simpa using hv
    simp [hv0]
  | succ n ih =>
    rw [List.ofFn_succ]
    simp only [List.foldr_cons,Fin.val_zero, Fin.val_succ]
    have h : v/2 < 2^n := by rw [pow_succ] at hv; omega
    have tail (i : Fin n) : v.testBit (i.val+1) = (v/2).testBit i.val := by
      simpa [Nat.shiftRight_one, Nat.add_comm] using (show (v >>> 1).testBit i.val = v.testBit (1+i.val) from Nat.testBit_shiftRight v).symm
    simp_rw [tail]
    rw [ih _ h]
    have hb := Nat.bit_testBit_zero_shiftRight_one v
    cases e : v.testBit 0 <;> simpa [e,Nat.bit,Nat.shiftRight_one, two_mul, Nat.add_comm,Nat.add_assoc] using hb

theorem node_roundtrip {n k : ℕ} (h : 1 ≤ k) (h' : k ≤ 2^n) :
    nodeOf (nodeBits n k) = k := by
  have := fold_bits n (k-1) (by omega)
  unfold nodeOf nodeBits
  rw [this]
  omega

def solutionIndex (x : ℚ) : ℕ := ⌊(x-2)/6⌋.toNat

theorem decode (C : Circuit) (hC : C.WF) (p : Fin 2 → ℚ)
    (h : InGroupXCell C (fun i => (p i:ℝ))) :
    Iter.answer (encCircuit C) (nodeBits C.n (solutionIndex (p 1))) := by
  obtain ⟨k,hk,r,_,_,_,_,hl,hu⟩ := h
  change 6*(k:ℝ)+2 ≤ (p 1:ℝ) at hl
  change (p 1:ℝ) ≤ 6*(k:ℝ)+3 at hu
  have hlo : (6*k+2:ℚ) ≤ p 1 := by exact_mod_cast hl
  have hhi : p 1 ≤ (6*k+3:ℚ) := by exact_mod_cast hu
  have he : solutionIndex (p 1) = k := by
    unfold solutionIndex
    rw [show ⌊(p 1-2)/6⌋ = (k:ℤ) from Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)]
    simp
  rw [he]
  exact ⟨C,hC,rfl,by simp [nodeBits],by simpa only [node_roundtrip hk.1 hk.2.1] using hk.2.2⟩
end GroupAnswer
end

section
namespace ConstrSOSP.SmallIter

noncomputable section
open Classical

noncomputable def scan (C : Circuit) : ℕ → ℕ
  | 0 => 1
  | k+1 => if InSolutions C (k+1) then k+1 else scan C k

theorem exists_solution (C : Circuit) (wf : C.WF) (h1 : 1 < C.app 1) : ∃ k, InSolutions C k := by
  let U := (Finset.range (2^C.n+1)).filter (fun k => k ≥ 1 ∧ k < C.app k)
  have mem (k : ℕ) : k ∈ U ↔ k ≤ 2^C.n ∧ 1 ≤ k ∧ k < C.app k := by
    simp only [U,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]
  have hu : U.Nonempty := ⟨1,(mem 1).mpr ⟨one_le_pow₀ (by decide),le_rfl,h1⟩⟩
  let k := U.max' hu
  have hk := (mem k).mp (U.max'_mem hu)
  have hnext := GroupXPatterns.outputs C wf k
  by_cases hd : C.app (C.app k) < C.app k
  · exact ⟨C.app k,hnext.1,hnext.2,Or.inl hd⟩
  · by_cases he : C.app (C.app k) = C.app k
    · exact ⟨k,hk.2.1,hk.1,Or.inr ⟨hk.2.2,he⟩⟩
    · have hm := U.le_max' (C.app k) ((mem _).mpr ⟨hnext.2,hnext.1,by omega⟩)
      change C.app k ≤ k at hm
      omega

private theorem scan_correct (C : Circuit) (b : ℕ) (h : ∃ k ≤ b, InSolutions C k) : InSolutions C (scan C b) := by
  induction b with
  | zero =>
    obtain ⟨k,hk,hs⟩ := h
    have := hs.1
    omega
  | succ b ih =>
    rw [scan]
    split
    · assumption
    · rename_i hn
      apply ih
      obtain ⟨k,hk,hs⟩ := h
      have hb : k ≠ b+1 := fun e => hn (e ▸ hs)
      exact ⟨k,by omega,hs⟩

theorem small_answer (C : Circuit) (wf : C.WF) (h1 : 1 < C.app 1) (small : gridN C.n < 10^40) :
    Iter.answer (encCircuit C) (nodeBits C.n (scan C (10^40))) := by
  have ⟨k,hk⟩ := exists_solution C wf h1
  have hk' := hk.2.1
  unfold gridN at small
  have h := scan_correct C (10^40) ⟨k, by omega,hk⟩
  exact ⟨C,wf,rfl,by simp [nodeBits],by simpa only [GroupAnswer.node_roundtrip h.1 h.2.1] using h.2.2⟩
end
end ConstrSOSP.SmallIter
end

section
namespace NormReg
abbrev E := Fin 2 → ℝ
theorem en_scale (s : ℝ) (hs : 0 ≤ s) (v : E) :
    ApproxVI.euclNorm (s • v) = s * ApproxVI.euclNorm v := by
  unfold ApproxVI.euclNorm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs]

end NormReg
end

section
open ConstrSOSP
open scoped BigOperators
namespace HessTaylor
abbrev E := Fin 2 → ℝ

private theorem cs {I : Type*} [Fintype I] (x y : I → ℝ) :
    |∑ i, x i*y i| ≤ Real.sqrt (∑ i, x i^2)*Real.sqrt (∑ i, y i^2) := by
  calc
    _ ≤ ∑ i, |x i*y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by simpa [abs_mul,sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |x i|) (fun i => |y i|)

private theorem quad (Q : Matrix (Fin 2) (Fin 2) ℝ) (v : E) :
    |v ⬝ᵥ (Q.mulVec v)| ≤ ParamSDPTraj.frob Q * (ApproxVI.euclNorm v)^2 := by
  have h := cs (fun i : Fin 2 × Fin 2 => Q i.1 i.2) (fun i => v i.1 * v i.2)
  simp only [Fintype.sum_prod_type] at h

  have hn : 0 ≤ ∑ i, v i^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold ParamSDPTraj.frob ApproxVI.euclNorm
  rw [Real.sq_sqrt hn]
  convert h using 1
  · congr 1
    simp [dotProduct,Matrix.mulVec,Fin.sum_univ_two]; ring
  · congr 1
    rw [show (∑ i, ∑ j, (v i*v j)^2) = (∑ i, v i^2)^2 by simp [Fin.sum_univ_two]; ring]
    exact (Real.sqrt_sq hn).symm

private theorem compare {f g df dg : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (df x) x)
    (hg : ∀ x, HasDerivAt g (dg x) x) (h0 : f 0 ≤ g 0)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, df t ≤ dg t) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    f t ≤ g t := by
  have hd (s : ℝ) := (hg s).sub (hf s)
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0:ℝ) 1)
    (f := fun s => g s-f s) (f' := fun s => dg s-df s)
    (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).hasDerivWithinAt)
    (fun s hs => sub_nonneg.mpr (h s (interior_subset hs)))
  have hmt := hm (by simp : (0:ℝ) ∈ Set.Icc 0 1) ht ht.1
  dsimp at hmt
  linarith

private theorem bound_abs {f b df db : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (df x) x)
    (hb : ∀ x, HasDerivAt b (db x) x) (f0 : f 0 = 0) (b0 : b 0 = 0)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, |df t| ≤ db t) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |f t| ≤ b t := by
  have hu := compare hf hb (by simp [f0,b0]) (fun s hs => (abs_le.mp (h s hs)).2) t ht
  have hl := compare (f := fun s => -f s) (df := fun s => -df s) (fun s => (hf s).neg)
    hb (by simp [f0,b0]) (fun s hs => by linarith [(abs_le.mp (h s hs)).1]) t ht
  rw [abs_le]; constructor <;> linarith

theorem univTaylor {f g H : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, HasDerivAt g (H x) x) (A B : ℝ)
    (gLip : ∀ s ∈ Set.Icc (0:ℝ) 1, |g s-g 0| ≤ A*s)
    (hLip : ∀ s ∈ Set.Icc (0:ℝ) 1, |H s-H 0| ≤ B*s) :
    |f 1-f 0-g 0| ≤ A/2 ∧ |f 1-f 0-g 0-H 0/2| ≤ B/6 := by
  have parab (a t : ℝ) : HasDerivAt (fun s => a*s^2/2) (a*t) t := by
    apply ((((hasDerivAt_id t).pow 2).const_mul a).div_const 2).congr_deriv; dsimp; ring
  have e1 (t : ℝ) : HasDerivAt (fun s => f s-f 0-s*g 0) (g t-g 0) t := by
    apply (((hf t).sub_const (f 0)).sub ((hasDerivAt_id t).mul_const (g 0))).congr_deriv; simp
  have e2 (t : ℝ) : HasDerivAt (fun s => g s-g 0-s*H 0) (H t-H 0) t := by
    apply (((hg t).sub_const (g 0)).sub ((hasDerivAt_id t).mul_const (H 0))).congr_deriv; simp
  have h1 := bound_abs e1 (parab A) (by simp) (by simp) gLip 1 (by simp)
  have h2 := bound_abs e2 (parab B) (by simp) (by simp) hLip
  have e3 (t : ℝ) : HasDerivAt (fun s => f s-f 0-s*g 0-H 0*s^2/2)
      (g t-g 0-t*H 0) t := by apply ((e1 t).sub (parab (H 0) t)).congr_deriv; ring
  have cube (t : ℝ) : HasDerivAt (fun s => B*s^3/6) (B*t^2/2) t := by
    apply ((((hasDerivAt_id t).pow 3).const_mul B).div_const 6).congr_deriv; dsimp; ring
  have h3 := bound_abs e3 cube (by simp) (by simp) h2 1 (by simp)
  exact ⟨by simpa using h1,by simpa using h3⟩
end HessTaylor
end

section
open ConstrSOSP
namespace HessTaylor

private theorem expand (d : E →L[ℝ] ℝ) (v : E) :
    d v = (fun i => d (Pi.single i 1)) ⬝ᵥ v := by
  have h : v = v 0 • Pi.single 0 (1:ℝ) + v 1 • Pi.single 1 (1:ℝ) := by
    ext i; fin_cases i <;> simp [Pi.single_apply]
  conv_lhs => rw [h]
  simp [dotProduct, Fin.sum_univ_two,mul_comm]

private theorem along (F : E → ℝ) (x v : E) (s : ℝ)
    (hd : DifferentiableAt ℝ F (x+s • v)) :
    HasDerivAt (fun t : ℝ => F (x+t • v)) (gradVec F (x+s • v) ⬝ᵥ v) s := by
  have line : HasDerivAt (fun t : ℝ => x+t • v) v s := by
    simpa using ((hasDerivAt_id s).smul_const v).const_add x
  exact (hd.hasFDerivAt.comp_hasDerivAt s line).congr_deriv (expand _ _)

private theorem along2 (F : E → ℝ) (hf : ContDiff ℝ 2 F) (x v : E) (s : ℝ) :
    HasDerivAt (fun t : ℝ => gradVec F (x+t • v) ⬝ᵥ v)
      (v ⬝ᵥ (hessMat F (x+s • v)).mulVec v) s := by
  have dj (j : Fin 2) : Differentiable ℝ (fun w => gradVec F w j) := by
    unfold gradVec
    exact ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)).clm_apply (differentiable_const _)
  have hd (j : Fin 2) := along (fun w => gradVec F w j) x v s (dj j _)
  have h := ((hd 0).mul_const (v 0)).add ((hd 1).mul_const (v 1))
  rw [show (fun t : ℝ => gradVec F (x+t • v) ⬝ᵥ v) = ((fun t : ℝ => gradVec F (x+t • v) 0 * v 0) + (fun t : ℝ => gradVec F (x+t • v) 1 * v 1)) by funext t; simp [dotProduct, Fin.sum_univ_two]]
  apply h.congr_deriv
  simp [dotProduct,Matrix.mulVec,Fin.sum_univ_two,gradVec,hessMat]; ring

private theorem cs' (x y : E) : |x ⬝ᵥ y| ≤ ApproxVI.euclNorm x*ApproxVI.euclNorm y := by
  calc
    _ ≤ ∑ i, |x i*y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by simpa [ApproxVI.euclNorm, abs_mul,sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |x i|) (fun i => |y i|)

private theorem quad' (Q : Matrix (Fin 2) (Fin 2) ℝ) (v : E) :
    |v ⬝ᵥ (Q.mulVec v)| ≤ ParamSDPTraj.frob Q * (ApproxVI.euclNorm v)^2 := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun i : Fin 2 × Fin 2 => |Q i.1 i.2|) (fun i => |v i.1*v i.2|)
  simp only [Fintype.sum_prod_type,sq_abs,← abs_mul] at h
  have hn : 0 ≤ ∑ i, v i^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold ParamSDPTraj.frob ApproxVI.euclNorm
  rw [Real.sq_sqrt hn]
  rw [show (∑ i, ∑ j, (v i*v j)^2) = (∑ i, v i^2)^2 by simp [Fin.sum_univ_two]; ring, Real.sqrt_sq hn] at h
  apply le_trans _ h
  have hs : v ⬝ᵥ Q.mulVec v = ∑ i, ∑ j, Q i j*(v i*v j) := by
    simp [dotProduct,Matrix.mulVec,Fin.sum_univ_two]; ring
  rw [hs]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)

theorem taylor (F : E → ℝ) (hf : ContDiff ℝ 2 F) (x y : E)
    (hg : ∀ s ∈ Set.Icc (0:ℝ) 1,
      ApproxVI.euclNorm (gradVec F (x+s • (y-x))-gradVec F x) ≤ s*ApproxVI.euclNorm (y-x))
    (hh : ∀ s ∈ Set.Icc (0:ℝ) 1,
      ParamSDPTraj.frob (hessMat F (x+s • (y-x))-hessMat F x) ≤ s*ApproxVI.euclNorm (y-x)) :
    |F y-F x-gradVec F x ⬝ᵥ (y-x)| ≤ 1/2*ApproxVI.euclNorm (y-x)^2 ∧
    |F y-F x-gradVec F x ⬝ᵥ (y-x)-1/2*((y-x) ⬝ᵥ (hessMat F x).mulVec (y-x))| ≤ 1/6*ApproxVI.euclNorm (y-x)^3 := by
  let v := y-x
  let D := ApproxVI.euclNorm v
  let path := fun s : ℝ => x+s • v
  have p0 : path 0 = x := by simp [path]
  have p1 : path 1 = y := by simp [path,v]
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have ha := univTaylor (f := fun s => F (path s)) (g := fun s => gradVec F (path s) ⬝ᵥ v)
    (H := fun s => v ⬝ᵥ (hessMat F (path s)).mulVec v)
    (fun s => along F x v s (hf.differentiable (by norm_num) _)) (along2 F hf x v)
    (D^2) (D^3)
  have gbound (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
      |gradVec F (path s) ⬝ᵥ v-gradVec F (path 0) ⬝ᵥ v| ≤ D^2*s := by
    rw [p0,← sub_dotProduct]
    calc
      _ ≤ _ := cs' _ _
      _ ≤ (s*D)*D := mul_le_mul_of_nonneg_right (hg s hs) hD
      _ = _ := by ring
  have hbound (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
      |v ⬝ᵥ (hessMat F (path s)).mulVec v-v ⬝ᵥ (hessMat F (path 0)).mulVec v| ≤ D^3*s := by
    rw [p0,← dotProduct_sub,← Matrix.sub_mulVec]
    calc
      _ ≤ _ := quad' _ _
      _ ≤ (s*D)*D^2 := mul_le_mul_of_nonneg_right (hh s hs) (sq_nonneg _)
      _ = _ := by ring
  obtain ⟨h1,h2⟩ := ha gbound hbound
  rw [p0,p1] at h1 h2
  simpa [D,v,div_eq_mul_inv,mul_comm] using And.intro h1 h2
end HessTaylor
end

section
open ConstrSOSP
namespace ValidFramed
abbrev E := Fin 2 → ℝ

private theorem boxRect (z : E) :
    z ∈ Poly boxA boxB ↔ ∀ i, 0 ≤ z i ∧ z i ≤ 1 := by
  change (∀ j, boxA j ⬝ᵥ z ≤ boxB j) ↔ _
  simp [Fin.forall_fin_succ,dotProduct,Fin.sum_univ_two,boxA,boxB]; tauto

private theorem eucl_swap (x y : E) :
    ApproxVI.euclNorm (x-y) = ApproxVI.euclNorm (y-x) := by
  simp only [ApproxVI.euclNorm, Pi.sub_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem no_bad (C : Circuit) (wf : C.WF) (x y : E) (hx : x ∈ Poly boxA boxB) (hy : y ∈ Poly boxA boxB) :
    let F := Fnorm C
    NoViolation 1 1 1 x (F x) (gradVec F x) (hessMat F x) y (F y) (gradVec F y) (hessMat F y) := by
  obtain ⟨hs,R⟩ := frame_regularity C wf
  let N : ℝ := gridN C.n
  have hn : (1:ℝ) ≤ N := by dsimp [N]; exact_mod_cast (show 1 ≤ gridN C.n by unfold gridN; omega)
  have hn0 : 0 < N := by linarith
  have h0 : 5/(256*N^2) ≤ 1 := by apply (div_le_iff₀ (by positivity)).mpr; nlinarith [sq_nonneg (N-1)]
  have h1 : 25/(128*N) ≤ 1 := by apply (div_le_iff₀ (by positivity)).mpr; linarith
  have h2 : (125/128:ℝ) ≤ 1 := by norm_num
  have bound (p q : E) (hp : p ∈ Poly boxA boxB) (hq : q ∈ Poly boxA boxB) :=
    R p q hp hq
  have hD (p q : E) : 0 ≤ ApproxVI.euclNorm (p-q) := Real.sqrt_nonneg _
  have box (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) : x+s • (y-x) ∈ Poly boxA boxB := by
    apply (boxRect _).mpr
    intro i
    obtain ⟨ax,bx⟩ := (boxRect x).mp hx i
    obtain ⟨ay,by'⟩ := (boxRect y).mp hy i
    change 0 ≤ x i+s*(y i-x i) ∧ x i+s*(y i-x i) ≤ 1
    constructor
    · nlinarith [mul_nonneg hs.1 ay,mul_nonneg (sub_nonneg.mpr hs.2) ax]
    · nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr by'),mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr bx)]
  have scale (s : ℝ) (hs : 0 ≤ s) : 1*ApproxVI.euclNorm ((x+s • (y-x))-x) = s*ApproxVI.euclNorm (y-x) := by
    rw [show x+s • (y-x)-x = s • (y-x) by abel,one_mul,NormReg.en_scale _ hs]
  have g (s : ℝ) (ht : s ∈ Set.Icc (0:ℝ) 1) := (bound _ _ (box s ht) hx).2.1
  have h (s : ℝ) (ht : s ∈ Set.Icc (0:ℝ) 1) := (bound _ _ (box s ht) hx).2.2
  have T := HessTaylor.taylor (Fnorm C) hs x y
    (fun s hh => ((g s hh).trans (mul_le_mul_of_nonneg_right h1 (hD _ _))).trans_eq (scale s hh.1))
    (fun s hh => ((h s hh).trans (mul_le_mul_of_nonneg_right h2 (hD _ _))).trans_eq (scale s hh.1))
  dsimp only
  unfold NoViolation
  have H := bound x y hx hy
  refine ⟨H.1.trans (mul_le_mul_of_nonneg_right h0 (hD _ _)),
    H.2.1.trans (mul_le_mul_of_nonneg_right h1 (hD _ _)),
    H.2.2.trans (mul_le_mul_of_nonneg_right h2 (hD _ _)),?_⟩
  rwa [eucl_swap x y]

theorem valid (K T : ℕ) (C : Circuit) (wf : C.WF) (hN : 40 ≤ gridN C.n)
    (cf cg ch : List Bool)
    (total : ∀ x : Fin 2 → ℚ, (fun i => (x i:ℝ)) ∈ Poly boxA boxB →
      ∃ v g H, Evals K T cf cg ch x v g H)
    (correct : ∀ x : Fin 2 → ℚ, (fun i => (x i:ℝ)) ∈ Poly boxA boxB →
      ∀ v g H, Evals K T cf cg ch x v g H →
        (v:ℝ) = Fnorm C (fun i => (x i:ℝ)) ∧
        (∀ i, (g i:ℝ) = gradVec (Fnorm C) (fun i => (x i:ℝ)) i) ∧
        ∀ i j, (H i j:ℝ) = hessMat (Fnorm C) (fun i => (x i:ℝ)) i j) :
    ValidBox K (encInst (epsF (gridN C.n)) (sqrtEpsF (gridN C.n)) T cf cg ch) := by
  have hn : 0 < (gridN C.n:ℚ) := by exact_mod_cast (show 0 < gridN C.n by omega)
  refine ⟨_,_,T,cf,cg,ch,rfl,?_,?_,?_,total,?_,?_⟩
  · unfold epsF; norm_num [c0,eps0]; positivity
  · unfold sqrtEpsF; norm_num [c0,eps0]; positivity
  · unfold sqrtEpsF epsF; ring
  · intro x y hx hy vx gx Hx vy gy Hy ex ey
    obtain ⟨v1,g1,H1⟩ := correct x hx _ _ _ ex
    obtain ⟨v2,g2,H2⟩ := correct y hy _ _ _ ey
    have e1 : Matrix.of (fun i j => (Hx i j:ℝ)) = hessMat (Fnorm C) (fun i => (x i:ℝ)) := by ext i j; exact H1 i j
    have e2 : Matrix.of (fun i j => (Hy i j:ℝ)) = hessMat (Fnorm C) (fun i => (y i:ℝ)) := by ext i j; exact H2 i j
    rw [v1,v2,funext g1,funext g2,e1,e2]
    exact no_bad C wf _ _ hx hy
  · intro x hx v g H ex hk
    obtain ⟨_,hg,_⟩ := correct x hx v g H ex
    rw [funext hg] at hk
    exact frame_kkt_margin C wf hN _ hk
end ValidFramed
end

section
namespace ConstrSOSP.RedAnswer
open QAlgorithms.LocalHamiltonian CardinalMatching
def raw (C : Circuit) (z : Fin 2 → ℚ) (i : Fin 2) : ℚ :=
  (frameS C.n : ℚ) * z i - frameM C.n

theorem decode (K T : ℕ) (C : Circuit) (wf : C.WF) (cf cg ch : List Bool)
    (xfer : ∀ z, IsSOSP boxA boxB (epsF (gridN C.n)) (sqrtEpsF (gridN C.n)) z
      (gradVec (Fnorm C) z) (hessMat (Fnorm C) z) →
      InGroupXCell C (fun i => (frameS C.n:ℝ) * z i - frameM C.n))
    (correct : ∀ x : Fin 2 → ℚ, (fun i => (x i:ℝ)) ∈ Poly boxA boxB →
      ∀ v g H, Evals K T cf cg ch x v g H →
        (v:ℝ) = Fnorm C (fun i => (x i:ℝ)) ∧
        (∀ i, (g i:ℝ) = gradVec (Fnorm C) (fun i => (x i:ℝ)) i) ∧
        ∀ i j, (H i j:ℝ) = hessMat (Fnorm C) (fun i => (x i:ℝ)) i j)
    (word : List Bool)
    (hw : (InteriorSospBox K).answer (encInst (epsF (gridN C.n)) (sqrtEpsF (gridN C.n)) T cf cg ch) word) :
    ∃ z : Fin 2 → ℚ, word = encRatVec 2 z ∧
      Iter.answer (encCircuit C) (nodeBits C.n (GroupAnswer.solutionIndex (raw C z 1))) := by
  obtain ⟨a,b,T',f,g,h,z,v,grad,H,he,hw,eval,stat⟩ := hw
  obtain ⟨ea,eb,et,ef,eg,eh⟩ := WireUnique.inst_inj he
  subst a; subst b; subst T'; subst f; subst g; subst h
  have hbox := interior_subset stat.1
  obtain ⟨_,hg,hh⟩ := correct z hbox v grad H eval
  have hH : Matrix.of (fun i j => (H i j:ℝ)) = hessMat (Fnorm C) (fun i => (z i:ℝ)) := by
    ext i j; exact hh i j
  rw [funext hg,hH] at stat
  have hx := xfer _ stat
  refine ⟨z,hw,GroupAnswer.decode C wf (raw C z) ?_⟩
  simpa [raw] using hx
end ConstrSOSP.RedAnswer
end

section
namespace ConstrSOSP.TagInput
open CookPvsNP

private def bags {A : Type} (k : Bool) (s t : List A) : Bool → List A := fun j => if j=k then s else t

private def act {A : Type} (k : Bool) (f : A → A) (h : Bool → Option A) (j : Bool) : StackAct A :=
  if j=k then .pop else match h k with | some a => .push (f a) | none => .keep

private def shift {A : Type} (k : Bool) (f : A → A) : StackProg Bool A :=
  .loop (fun h => (h k).isSome) (.act (act k f))

private theorem shift_run {A : Type} (k : Bool) (f : A → A) (s t : List A) :
    (shift k f).Exec (bags k s t) (bags k [] ((s.map f).reverse ++ t)) (3*s.length+1) := by
  induction s generalizing t with
  | nil =>
    simp only [List.map_nil,List.reverse_nil,List.nil_append,List.length_nil,Nat.mul_zero,Nat.zero_add]
    apply StackProg.Exec.loopFalse
    simp [bags]
  | cons a s ih =>
    have step : (StackProg.act (act k f)).Exec
        (bags k (a::s) t) (bags k s (f a::t)) 1 := by
      convert StackProg.Exec.act _ (bags k (a::s) t) using 1
      funext j
      by_cases h : j=k <;> simp [act,StackProg.applyAct,bags,h,StackAct.apply]
    have tailRun := ih (f a::t)
    have hrun := StackProg.Exec.loopTrue (test:=fun h : Bool → Option A => (h k).isSome)
      (by simp [bags]) step tailRun
    change (shift k f).Exec _ _ _ at hrun
    simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.mul_add,Nat.mul_one] using (show (shift k f).Exec _ _ (3*(s.length+1)+1) by convert hrun using 1 <;> omega)

private theorem map_poly_same {A : Type} [Fintype A] [DecidableEq A] (f : A → A) :
    PolyTimeComputable (List.map f) := by
  obtain ⟨k,hk⟩ := polynomial_absorb 6 1 3
  apply stack_program_polytime (.seq (shift false f) (shift true id)) false false _ k
  intro w
  let out := w.map f
  have p := shift_run false f w []
  have q := shift_run true (id : A→A) out.reverse []
  have h1 : bags false [] out.reverse = bags true out.reverse [] := by funext j; cases j <;> rfl
  simp only [List.append_nil] at p
  rw [h1] at p
  simp only [List.map_id_fun,id_eq,List.reverse_reverse,List.append_nil,List.length_reverse] at q
  have comb := StackProg.Exec.seq p q
  refine ⟨bags true [] out,3*w.length+1+1+(3*out.length+1),?_,comb,by rfl⟩
  · have h := hk w.length
    simp only [pow_one] at h
    dsimp [out]; rw [List.length_map]; omega


abbrev Sym := Option (Bool ⊕ Bool)
def bit : Sym → Bool
  | some (.inl b) => b
  | some (.inr b) => b
  | none => false
def embed : Bool ↪ Sym := ⟨some ∘ Sum.inl,by intro a b h; simpa using h⟩

theorem poly : PolyTimeComputable (List.map bit) := by
  obtain ⟨Γ,fi,i,o,M,k,H⟩ := map_poly_same (embed ∘ bit)
  exact ⟨Γ,fi,i,embed.trans o,M,k,fun w => by
    simpa only [List.map_map,Function.comp_def,Function.Embedding.trans_apply] using H w⟩

theorem paired (s t : List Bool) :
    (s.map (some ∘ Sum.inl) ++ none :: t.map (some ∘ Sum.inr)).map bit = s ++ false::t := by
  simp [List.map_map,Function.comp_def,bit]
end ConstrSOSP.TagInput
end

section
namespace ConstrSOSP.DecProc
open OAI.ExactQuantumFactoring.BitStackProgram Procedure
open CookCodec CookGridProc CircuitEngine
noncomputable section
open Classical

private theorem bool_ok (k d u v : ℕ) :
    (decide (1≤k) && (decide (k≤d) && (decide (u<k) ||
    (decide (k<u) && (decide (v≤u) && decide (u≤v)))))) =
    @decide (1≤k ∧ k≤d ∧ (u<k ∨ k<u ∧ v=u)) (Classical.propDecidable _) := by
  have andB (a b : Prop) [Decidable a] [Decidable b] : (decide a && decide b) =
      @decide (a ∧ b) (Classical.propDecidable _) := by by_cases h : a <;> by_cases k : b <;> simp [h,k]
  have orB (a b : Prop) [Decidable a] [Decidable b] : (decide a || decide b) =
      @decide (a ∨ b) (Classical.propDecidable _) := by by_cases h : a <;> by_cases k : b <;> simp [h,k]
  rw [andB (v≤u) (u≤v),show (v≤u ∧ u≤v) = (v=u) from propext le_antisymm_iff.symm]
  rw [andB,orB,andB,andB]

private def predicate (j : ℕ) : Procedure circuitCode boolCode (fun w => @decide (InSolutions w.1 j) (Classical.propDecidable _)) := by
  let k := constant circuitCode Nat.bits j
  let c := identity circuitCode
  let u := appP.comp (c.pair k)
  let v := appP.comp (c.pair u)
  let a := binaryLe.comp ((constant circuitCode Nat.bits 1).pair k)
  let b := binaryLe.comp (k.pair powP)
  let lt := binaryLt.comp (u.pair k)
  let gt := binaryLt.comp (k.pair u)
  let l := binaryLe.comp (v.pair u)
  let r := binaryLe.comp (u.pair v)
  let eq := boolAnd.comp (l.pair r)
  let good := boolOr.comp (lt.pair (boolAnd.comp (gt.pair eq)))
  apply (boolAnd.comp (a.pair (boolAnd.comp (b.pair good)))).congrFun
  intro w
  change (decide (1≤j) && (decide (j≤2^w.1.n) && (decide (w.1.app j<j) ||
    (decide (j<w.1.app j) && (decide (w.1.app (w.1.app j) ≤ w.1.app j) && decide (w.1.app j ≤ w.1.app (w.1.app j))))))) = _
  exact bool_ok _ _ _ _

private theorem scanP (b : ℕ) : Nonempty (Procedure circuitCode Nat.bits (fun w => SmallIter.scan w.1 b)) := by
  induction b with
  | zero => exact ⟨constant circuitCode Nat.bits 1⟩
  | succ n ih =>
    exact ⟨(conditional (predicate (n+1)) (constant circuitCode Nat.bits (n+1)) ih.some).congrFun
      (by intro w; simp [SmallIter.scan])⟩

private def dimP : Procedure circuitCode unaryCode (fun c => c.1.n) := by
  let full := (identity CircuitEngine.W).precompose circuitCode
  let n := (first Nat.bits CircuitEngine.W).comp (readNatP.comp full)
  apply (truncatedUnary.comp (n.pair full)).congrFun
  intro w
  change min (encCircuit w.1).length (readNat (encCircuit w.1)).1 = _
  have hn := (wire_limits w []).1
  simp only [List.append_nil] at hn
  have hv : (readNat (encCircuit w.1)).1 = w.1.n := by simp only [encCircuit,List.append_assoc,readNat_enc]
  rw [hv,min_eq_right hn]

private def nodeP {j : Args → ℕ} (p : Procedure packing Nat.bits j) : Procedure packing CircuitEngine.W
    (fun a => nodeBits (circ a).n (j a)) := by
  let prev := (binarySub.comp (p.pair (constant packing Nat.bits 1))).result
    (ec:=CircuitEngine.W) (h:=fun x => (j x-1).bits) (by intro x;rfl)
  apply (pads.comp ((dimP.comp circuitP).pair prev)).congrFun
  intro x
  exact padded_bits _ _

def decodeIndex (a : Args) := GroupAnswer.solutionIndex ((frameS (circ a).n:ℚ)*a.2.2-frameM (circ a).n)

private def largeP : Procedure packing Nat.bits decodeIndex := by
  let y := (second ratCode ratCode).comp (second CE RPair)
  let s := natToRat.comp scaleNat
  let m := natToRat.comp marginNat
  let v := ratSub.comp ((ratMul.comp (s.pair y)).pair m)
  let u := ratSub.comp (v.pair (constant packing ratCode 2))
  let z := CookCoords.floorP.comp (ratMul.comp (u.pair (constant packing ratCode (1/6))))
  apply (conditional (intSign.comp z) (constant packing Nat.bits 0) (intAbs.comp z)).congrFun
  intro w
  dsimp only [decodeIndex,GroupAnswer.solutionIndex,Function.comp_apply]
  simp only [one_div,← div_eq_mul_inv]
  split <;> simp_all <;> omega

def pickB (b : ℕ) (a : Args) := if b ≤ gridN (circ a).n then decodeIndex a else SmallIter.scan (circ a) b

theorem typedB (b : ℕ) : Nonempty (Procedure packing CircuitEngine.W (fun a => nodeBits (circ a).n (pickB b a))) := by
  let cmp := binaryLe.comp ((constant packing Nat.bits b).pair gridNat)
  refine ⟨nodeP ((conditional cmp largeP ((scanP b).some.comp circuitP)).congrFun ?_)⟩
  intro w
  by_cases hh : b ≤ gridN (circ w).n <;> simp only [pickB,Function.comp_apply,decide_eq_true_eq,hh,if_true,if_false]
  all_goals rfl

abbrev pick := pickB (10^40)
theorem typed : Nonempty (Procedure packing CircuitEngine.W (fun a => nodeBits (circ a).n (pick a))) := typedB (10^40)

end
end ConstrSOSP.DecProc
end

section
namespace ConstrSOSP.DEC
open OAI.ExactQuantumFactoring.BitStackProgram Procedure
open CookCodec QAlgorithms.LocalHamiltonian CardinalMatching CookGridProc
open CookPvsNP
private def suffix (a : Args) : Word := false :: encRatVec 2 (point a)
private def source (a : Args) := encCircuit a.1.1 ++ suffix a

private theorem body_suffix (a : Args) :
    suffix a = (false :: encBin 2) ++ (encRat a.2.1 ++ encRat a.2.2) := by
  have ff : List.finRange 2 = [0,1] := rfl
  simp [suffix,encRatVec,ff,point]

private noncomputable def unpack : Procedure source packing id := by
  let ps := CircuitEngine.splitP.precompose (fun a : Args => (a.1,suffix a))
  let c := (first CircuitEngine.circuitCode W).comp ps
  let s := (second CircuitEngine.circuitCode W).comp ps
  let t := (tail.iterateLinear 0 (by intro a; simp)).comp ((constant source unaryCode (false::encBin 2).length).pair s)
  let x := readRatP.comp t
  let y := readRatP.comp ((second ratCode W).comp x)
  apply (c.pair (((first ratCode W).comp x).pair ((first ratCode W).comp y))).congrFun
  intro a
  have rem : (List.tail^[(false::encBin 2).length]) (suffix a) = encRat a.2.1 ++ encRat a.2.2 := by
    rw [CircuitEngine.iterate_tails,body_suffix]; simp
  change (a.1, (readRat ((List.tail^[(false::encBin 2).length]) (suffix a))).1,
    (readRat (readRat ((List.tail^[(false::encBin 2).length]) (suffix a))).2).1) = _
  rw [rem,readRat_enc]
  rw [← List.append_nil (encRat a.2.2),readRat_enc]
  rfl

theorem decoder : ∃ dec : List TagInput.Sym → List Bool, PolyTimeComputable dec ∧
    ∀ (C : CircuitEngine.Good) (p : Fin 2 → ℚ),
      dec ((encCircuit C.1).map (some ∘ Sum.inl) ++ none :: (encRatVec 2 p).map (some ∘ Sum.inr)) =
      nodeBits C.1.n (DecProc.pick (C,p 0,p 1)) := by
  obtain ⟨F,hp,h⟩ := CookProcedure.extend (DecProc.typed.some.comp unpack)
  refine ⟨F ∘ List.map TagInput.bit,?_,?_⟩
  · obtain ⟨Γ,hΓ,i,o,M,k,H⟩ := TagInput.poly
    obtain ⟨Γ',hΓ',i',o',M',k',H'⟩ := hp
    letI := hΓ
    letI := hΓ'
    exact tm_compose_poly_witness i o M k i' o' M' k' _ _ H H'
  · intro C p
    rw [Function.comp_apply,TagInput.paired]
    have ep : p = point (C,p 0,p 1) := by ext i; fin_cases i <;> rfl
    have ee : encCircuit C.1 ++ false :: encRatVec 2 p = source (C,p 0,p 1) := by
      unfold source suffix; rw [← ep]
    rw [ee]
    exact h (C,p 0,p 1)
end ConstrSOSP.DEC
end

section
namespace ConstrSOSP.HardEnd
open CardinalMatching
abbrev Good := CircuitEngine.Good
def seed : Good := ⟨⟨3,[],[0,1,2]⟩,by simp [Circuit.WF]⟩
def selectC (c : Good) : Good := if 10^40 ≤ gridN c.1.n then c else seed
structure Codes where
  T : ℕ
  f : List Bool
  g : List Bool
  h : List Bool
def instanceWord (C : Circuit) (r : Codes) := encInst (epsF (gridN C.n)) (sqrtEpsF (gridN C.n)) r.T r.f r.g r.h
def Correct (K : ℕ) (C : Circuit) (r : Codes) :=
  ∀ x : Fin 2 → ℚ, (fun i => (x i:ℝ)) ∈ Poly boxA boxB →
    ∀ v g H, Evals K r.T r.f r.g r.h x v g H →
      (v:ℝ) = Fnorm C (fun i => (x i:ℝ)) ∧
      (∀ i, (g i:ℝ) = gradVec (Fnorm C) (fun i => (x i:ℝ)) i) ∧
      ∀ i j, (H i j:ℝ) = hessMat (Fnorm C) (fun i => (x i:ℝ)) i j
def Total (K : ℕ) (r : Codes) :=
  ∀ x : Fin 2 → ℚ, (fun i => (x i:ℝ)) ∈ Poly boxA boxB → ∃ v g H, Evals K r.T r.f r.g r.h x v g H

theorem assembled (K : ℕ) (make : Good → Codes) (red : List Bool → List Bool)
    (hred : CookPvsNP.PolyTimeComputable red)
    (write : ∀ c : Good, red (encCircuit c.1) = instanceWord (selectC c).1 (make (selectC c)))
    (htotal : ∀ c, Total K (make c)) (hcorrect : ∀ c, Correct K c.1 (make c))
    (loc : ∀ (c : Good), 1 < c.1.app 1 → 10^40 ≤ gridN c.1.n →
      ∀ z : Fin 2 → ℝ, IsSOSP boxA boxB (epsF (gridN c.1.n)) (sqrtEpsF (gridN c.1.n))
        z (gradVec (Fnorm c.1) z) (hessMat (Fnorm c.1) z) →
      InGroupXCell c.1 (fun i => (frameS c.1.n:ℝ)*z i-frameM c.1.n)) :
    ∃ dec : List TagInput.Sym → List Bool, CookPvsNP.PolyTimeComputable dec ∧
      (∀ s, Iter.valid s → (InteriorSospBox K).valid (red s) ∧
        ∀ t, (InteriorSospBox K).answer (red s) t →
          Iter.answer s (dec (s.map (some ∘ Sum.inl) ++ none :: t.map (some ∘ Sum.inr)))) ∧
      ∀ C : Circuit, C.WF → 1 < C.app 1 → 10^40 ≤ gridN C.n →
        ∃ T f g h, red (encCircuit C) = encInst (epsF (gridN C.n)) (sqrtEpsF (gridN C.n)) T f g h ∧
          Correct K C ⟨T,f,g,h⟩ := by
  obtain ⟨dec,hd,hr⟩ := DEC.decoder
  refine ⟨dec,hd,?_,?_⟩
  · rintro _ ⟨C,wf,rfl,h1⟩
    let c : Good := ⟨C,wf⟩
    have hwrite := write c
    have selected : 40 ≤ gridN (selectC c).1.n := by
      unfold selectC
      split
      · omega
      · decide
    have valid := ValidFramed.valid K (make (selectC c)).T (selectC c).1 (selectC c).2 selected
      _ _ _ (htotal _) (hcorrect _)
    constructor
    · rw [hwrite]; exact valid
    · intro t ht
      rw [hwrite] at ht
      by_cases large : 10^40 ≤ gridN c.1.n
      · have hh : selectC c = c := if_pos large
        rw [hh] at ht
        obtain ⟨x,ex,answer⟩ := RedAnswer.decode K (make c).T c.1 c.2 _ _ _ (loc c h1 large) (hcorrect c) t ht
        subst t
        rw [hr c x]
        change Iter.answer (encCircuit C) (nodeBits C.n (DecProc.pick (c,x 0,x 1)))
        have e : DecProc.pick (c,x 0,x 1) = GroupAnswer.solutionIndex (RedAnswer.raw c.1 x 1) := by
          change (if 10^40 ≤ gridN c.1.n then _ else _) = _
          rw [if_pos large]; rfl
        rw [e]; exact answer
      · obtain ⟨_,_,_,_,_,_,x,_,_,_,_,et,_,_⟩ := ht
        subst t
        rw [hr c x]
        change Iter.answer (encCircuit C) (nodeBits C.n (DecProc.pick (c,x 0,x 1)))
        have e : DecProc.pick (c,x 0,x 1) = SmallIter.scan c.1 (10^40) := by
          change (if 10^40 ≤ gridN c.1.n then _ else _) = _
          rw [if_neg large]; congr 1
        rw [e]
        exact SmallIter.small_answer c.1 c.2 h1 (lt_of_not_ge large)
  · intro C wf _ large
    let c : Good := ⟨C,wf⟩
    have hh : selectC c = c := if_pos large
    refine ⟨(make c).T,(make c).f,(make c).g,(make c).h,?_,hcorrect c⟩
    change red (encCircuit c.1) = instanceWord c.1 (make c)
    simpa only [hh] using write c
end ConstrSOSP.HardEnd
end

section
namespace ConstrSOSP.HardEncode
open OAI.ExactQuantumFactoring.BitStackProgram Procedure
open QAlgorithms.LocalHamiltonian CircuitEngine HardEnd
abbrev EW := (id : List Bool → List Bool)
noncomputable section

def nP : Procedure circuitCode Nat.bits (fun a : HardEnd.Good => gridN a.1.n) :=
  binaryAdd.comp ((binaryMul.comp ((constant circuitCode Nat.bits 6).pair powP)).pair (constant circuitCode Nat.bits 6))

def selectP : Procedure circuitCode circuitCode selectC := by
  let check := binaryLe.comp ((constant circuitCode Nat.bits (10^40)).pair nP)
  apply (conditional check (identity circuitCode) (constant circuitCode circuitCode seed)).congrFun
  intro w
  by_cases hh : 10^40 ≤ gridN w.1.n <;> simp [selectC,Function.comp_apply,hh]

def clockWord : Procedure unaryCode EW (fun n => List.replicate n true ++ [false]) := by
  let w : Procedure unaryCode EW (fun n => List.replicate n true) :=
    (identity unaryCode).result (by intro n; rfl)
  exact append.comp (w.pair (constant unaryCode EW [false]))

def lengthWord : Procedure EW EW (fun w => encBin w.length ++ w) := by
  let b := CookCodec.putNat.comp (unaryToBits.comp length)
  exact append.comp (b.pair (identity EW))

theorem encode (make : HardEnd.Good → Codes)
    (timeCode : Nonempty (Procedure circuitCode unaryCode (fun c => (make c).T)))
    (fcode : Nonempty (Procedure circuitCode EW (fun c => (make c).f)))
    (gcode : Nonempty (Procedure circuitCode EW (fun c => (make c).g)))
    (hcode : Nonempty (Procedure circuitCode EW (fun c => (make c).h))) :
    ∃ red : List Bool → List Bool, CookPvsNP.PolyTimeComputable red ∧
      ∀ c : HardEnd.Good, red (encCircuit c.1) = instanceWord (selectC c).1 (make (selectC c)) := by
  let n := natToRat.comp nP
  have np : Nonempty (Procedure circuitCode ratCode (fun c : HardEnd.Good => (gridN c.1.n:ℚ))) := ⟨n⟩
  have h1 := CookCoords.mulQ (CookCoords.constP ratCode (eps0^2))
    (CookCoords.invQ (CookCoords.mulQ (CookCoords.constP ratCode (c0^2)) (CookCoords.powQ np 4)))
  have h2 := CookCoords.mulQ (CookCoords.constP ratCode eps0)
    (CookCoords.invQ (CookCoords.mulQ (CookCoords.constP ratCode c0) (CookCoords.powQ np 2)))
  have hp : Nonempty (Procedure circuitCode ratCode (fun c : HardEnd.Good => epsF (gridN c.1.n))) := by
    simpa only [epsF,div_eq_mul_inv] using h1
  have hq : Nonempty (Procedure circuitCode ratCode (fun c : HardEnd.Good => sqrtEpsF (gridN c.1.n))) := by
    simpa only [sqrtEpsF,div_eq_mul_inv] using h2
  let limits := append.comp ((CookCodec.putRat.comp hp.some).pair (CookCodec.putRat.comp hq.some))
  let preambleBits := append.comp (limits.pair (clockWord.comp timeCode.some))
  let fg := append.comp ((lengthWord.comp fcode.some).pair (lengthWord.comp gcode.some))
  let tail := append.comp (fg.pair (lengthWord.comp hcode.some))
  have p : Nonempty (Procedure circuitCode EW (fun c : HardEnd.Good => instanceWord c.1 (make c))) := by
    refine ⟨(append.comp (preambleBits.pair tail)).congrFun ?_⟩
    intro c
    simp only [Function.comp_apply,instanceWord,encInst,List.append_assoc]
  obtain ⟨r,poly,ok⟩ := CookProcedure.extend (p.some.comp selectP)
  exact ⟨r,poly,ok⟩
end
end ConstrSOSP.HardEncode
end

section
open QAlgorithms.LocalHamiltonian CardinalMatching
namespace ConstrSOSP.WireEvals
abbrev Word := List Bool
def At (F G H : Word → Word) (c : Circuit) (x : Fin 2 → ℚ) :=
  let w := encCircuit c ++ encRat (x 0) ++ encRat (x 1)
  ∃ (v : ℚ) (g : Fin 2 → ℚ) (h : Fin 2 → Fin 2 → ℚ),
    F w = encRat v ∧ G w = encRatVec 2 g ∧ H w = encRatMatrix 2 h ∧
    (v:ℝ) = Fnorm c (fun i => (x i:ℝ)) ∧
    (∀ i, (g i:ℝ) = gradVec (Fnorm c) (fun i => (x i:ℝ)) i) ∧
    ∀ i j, (h i j:ℝ) = hessMat (Fnorm c) (fun i => (x i:ℝ)) i j

theorem evaluators : ∃ F G H : Word → Word, CookPvsNP.PolyTimeComputable F ∧
    CookPvsNP.PolyTimeComputable G ∧ CookPvsNP.PolyTimeComputable H ∧
    ∀ c : HardEnd.Good, ∀ x : Fin 2 → ℚ, (fun i => (x i:ℝ)) ∈ Poly boxA boxB → At F G H c.1 x := by
  obtain ⟨F,G,H,hf,hg,hh,spec⟩ := frame_polytime
  refine ⟨F,G,H,hf,hg,hh,?_⟩
  intro c x hx
  change (∀ j, boxA j ⬝ᵥ (fun i => (x i:ℝ)) ≤ boxB j) at hx
  simp [Fin.forall_fin_succ,dotProduct,Fin.sum_univ_two,boxA,boxB] at hx
  have q0 : (0:ℚ) ≤ x 0 := hx.2.2.1
  have q1 : (0:ℚ) ≤ x 1 := hx.2.2.2
  have r0 : x 0 ≤ 1 := by exact_mod_cast (show (x 0:ℝ) ≤ (1:ℝ) by tauto)
  have r1 : x 1 ≤ 1 := by exact_mod_cast (show (x 1:ℝ) ≤ (1:ℝ) by tauto)
  obtain ⟨⟨v,vv,vh⟩,⟨g,gv,gh⟩,⟨h,hv,hs⟩⟩ := spec c.1 c.2 (x 0) (x 1) q0 r0 q1 r1
  have e : ![(x 0:ℝ),(x 1:ℝ)] = fun i => (x i:ℝ) := by ext i; fin_cases i <;> rfl
  exact ⟨v,g,h,vv,gv,hv,e ▸ vh,e ▸ gh,e ▸ hs⟩

def Runner (K T : ℕ) (c : Circuit) (code : Word) (f : Word → Word) :=
  ∀ w : Word, RunOut K T code (encBin 2 ++ w) (f (encCircuit c ++ w))

theorem support (K : ℕ) (c : HardEnd.Good) (r : HardEnd.Codes) (F G H : Word → Word)
    (rf : Runner K r.T c.1 r.f F) (rg : Runner K r.T c.1 r.g G) (rh : Runner K r.T c.1 r.h H)
    (spec : ∀ x : Fin 2 → ℚ, (fun i => (x i:ℝ)) ∈ Poly boxA boxB → At F G H c.1 x) :
    HardEnd.Total K r ∧ HardEnd.Correct K c.1 r := by
  have all (x : Fin 2 → ℚ) (hx : (fun i => (x i:ℝ)) ∈ Poly boxA boxB) := spec x hx
  have run (x : Fin 2 → ℚ) (v : ℚ) (g : Fin 2 → ℚ) (h : Fin 2 → Fin 2 → ℚ)
      (fv : F (encCircuit c.1 ++ encRat (x 0) ++ encRat (x 1)) = encRat v)
      (gv : G (encCircuit c.1 ++ encRat (x 0) ++ encRat (x 1)) = encRatVec 2 g)
      (hv : H (encCircuit c.1 ++ encRat (x 0) ++ encRat (x 1)) = encRatMatrix 2 h) :
      Evals K r.T r.f r.g r.h x v g h := by
    let w := encRat (x 0) ++ encRat (x 1)
    have en : encBin 2 ++ w = encRatVec 2 x := by
      have ff : List.finRange 2 = [0,1] := rfl
      simp [encRatVec,ff,w]
    have fa := rf w; have ga := rg w; have ha := rh w
    simp only [w,List.append_assoc] at fv gv hv fa ga ha en
    rw [en,fv] at fa; rw [en,gv] at ga; rw [en,hv] at ha
    exact ⟨fa,ga,ha⟩
  constructor
  · intro x hx
    obtain ⟨v,g,h,hv,hg,hh,_⟩ := all x hx
    exact ⟨v,g,h,run x v g h hv hg hh⟩
  · intro x hx v g h evidence
    obtain ⟨v',g',h',fv,gv,hv,s⟩ := all x hx
    obtain ⟨rfl,rfl,rfl⟩ := WireUnique.evals_single evidence (run x v' g' h' fv gv hv)
    exact s
end ConstrSOSP.WireEvals
end

section
namespace ConstrSOSP.WireMachine
open CookPvsNP

variable {Γ : Type} {g q : ℕ} (M : TM Γ) (a : Γ ≃ Fin g) (s : M.Q ≃ Fin q)
variable (bits : Bool ↪ Γ)

@[reducible] def code : MCode where
  g := g
  q := q
  q₀ := s M.q₀
  qa := s M.qaccept
  qr := s M.qreject
  hne := fun h => M.accept_ne_reject (s.injective h)
  i0 := a (bits false)
  i1 := a (bits true)
  hi := by intro h; have := bits.injective (a.injective h); cases this
  δ := fun r b =>
    let t := M.δ (s.symm r) (b.map a.symm)
    (s t.1, t.2.1.map a, t.2.2)

def cfg (c : Cfg Γ M.Q) : Cfg (Fin (code M a s bits).g) (code M a s bits).toTM.Q :=
  ⟨s c.state,c.left.map (Option.map a),c.head.map a,c.right.map (Option.map a)⟩

@[simp] theorem halting (c : Cfg Γ M.Q) :
    (code M a s bits).toTM.IsHalting (cfg M a s bits c) ↔ M.IsHalting c := by
  simp [TM.IsHalting,code,MCode.toTM,cfg,s.injective.eq_iff]

private theorem head_map {X Y} (f : X → Y) (w : List (Option X)) :
    (w.map (Option.map f)).headD none = (w.headD none).map f := by
  cases w <;> rfl

@[simp] theorem step_cfg (c : Cfg Γ M.Q) :
    (code M a s bits).toTM.step (cfg M a s bits c) = cfg M a s bits (M.step c) := by
  unfold TM.step
  by_cases H : M.IsHalting c
  · rw [if_pos H,if_pos ((halting M a s bits c).2 H)]
  · rw [if_neg H,if_neg (mt (halting M a s bits c).1 H)]
    rcases c with ⟨st,l,h,r⟩
    rcases ht : M.δ st h with ⟨st',h',m⟩
    have he : (h.map a).map a.symm = h := by cases h <;> simp
    cases m <;> cases l <;> cases r <;>
      simp [cfg,MCode.toTM,code,he,ht]

@[simp] theorem run_cfg (n : ℕ) (c : Cfg Γ M.Q) :
    (code M a s bits).toTM.run n (cfg M a s bits c) = cfg M a s bits (M.run n c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (code M a s bits).toTM.step^[n+1] _ = cfg M a s bits (M.step^[n+1] c)
    rw [Function.iterate_succ_apply' (code M a s bits).toTM.step,Function.iterate_succ_apply' M.step]
    exact
      (congrArg (code M a s bits).toTM.step ih).trans (step_cfg M a s bits (M.run n c))

@[simp] theorem enc_sym (b : Bool) : (code M a s bits).inSym b = a (bits b) := by
  cases b <;> rfl

theorem init_cfg (w : List Bool) :
    (code M a s bits).toTM.init (w.map (code M a s bits).inSym) =
      cfg M a s bits (M.init (w.map bits)) := by
  cases w <;> simp [cfg,TM.init,code,MCode.toTM,List.map_map,Function.comp_def,MCode.inSym]
  rename_i b bs
  cases b <;> simp

private theorem drop_map {X Y} (f : X → Y) (w : List (Option X)) :
    (w.map (Option.map f)).dropWhile Option.isNone = (w.dropWhile Option.isNone).map (Option.map f) := by
  induction w with
  | nil => rfl
  | cons x w ih => cases x <;> simp [ih]

theorem output_cfg (c : Cfg Γ M.Q) :
    (code M a s bits).toTM.output (cfg M a s bits c) =
      (M.output c).map (Option.map a) := by
  change (((c.head :: c.right).map (Option.map a)).reverse.dropWhile Option.isNone).reverse = _
  rw [← List.map_reverse,drop_map,← List.map_reverse]
  rfl

theorem decode_bits (w : List Bool) :
    (code M a s bits).decodeOut (w.map (fun b => some (a (bits b)))) = some w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [List.map_cons,MCode.decodeOut,List.mapM_cons] at *
    rw [ih]
    have hn : a (bits false) ≠ a (bits true) := fun h => Bool.false_ne_true (bits.injective (a.injective h))
    cases b <;> simp [hn]

theorem realizes (n K T : ℕ) (w v : List Bool)
    (ht : n ≤ T * (w.length + 1)^K)
    (hh : M.HaltsWithin n (w.map bits))
    (hout : M.output (M.run n (M.init (w.map bits))) = v.map (some ∘ bits)) :
    RunOut K T (encMCode (code M a s bits)) w v := by
  have hfixed (k : ℕ) : M.run (n+k) (M.init (w.map bits)) = M.run n (M.init (w.map bits)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc,TM.run,Function.iterate_succ_apply']
      change M.step (M.run (n+k) _) = _
      rw [ih]
      exact if_pos hh
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le ht
  refine ⟨code M a s bits,rfl,?_,?_⟩
  · unfold TM.HaltsWithin
    rw [init_cfg,run_cfg,hd,hfixed,halting]
    exact hh
  · rw [init_cfg,run_cfg,hd,hfixed,output_cfg,hout,List.map_map]
    exact decode_bits M a s bits v

end ConstrSOSP.WireMachine


namespace ConstrSOSP.Hardwire
open CookPvsNP

abbrev State (Q : Type) (d p : ℕ) := Q ⊕ (Fin (d+1) ⊕ (Bool ⊕ Fin (p+1)))

variable {Γ : Type} [DecidableEq Γ] (M : TM Γ) (inp out : Bool ↪ Γ)
variable (d : ℕ) (p : List Bool)

abbrev base {Q d p} (x : Q) : State Q d p := Sum.inl x
abbrev skip {Q d p} (x : Fin (d+1)) : State Q d p := .inr (.inl x)
abbrev scan {Q d p} : State Q d p := .inr (.inr (.inl false))
abbrev back {Q d p} : State Q d p := .inr (.inr (.inl true))
abbrev emit {Q d p} (x : Fin (p+1)) : State Q d p := .inr (.inr (.inr x))

def put (j : Fin (p.length+1)) : State M.Q d p.length × Option Γ × Move :=
  match h : j.val with
  | 0 => (base M.q₀,none,.right)
  | k+1 => (emit ⟨k,by omega⟩,some (inp (p.getD k false)),.left)

@[reducible] def tm : TM Γ where
  Q := State M.Q d p.length
  q₀ := skip ⟨d,by omega⟩
  qaccept := base M.qaccept
  qreject := base M.qreject
  accept_ne_reject := fun h => M.accept_ne_reject (Sum.inl.inj h)
  δ := fun q x => match q with
    | .inl r => let t := M.δ r x; (base t.1,t.2)
    | .inr (.inl j) => match h : j.val with
      | 0 => (scan,none,.right)
      | k+1 => (if k=0 then scan else skip ⟨k,by omega⟩,none,.right)
    | .inr (.inr (.inl false)) => match x with
      | none => (back,none,.left)
      | some y => (scan,some (inp (decide (y = out true))),.right)
    | .inr (.inr (.inl true)) => match x with
      | none => put M inp d p ⟨p.length,by omega⟩
      | some _ => (back,x,.left)
    | .inr (.inr (.inr j)) => put M inp d p j

def extend {X : Type} (xs ys : List (Option X)) : Prop :=
  ∃ k : ℕ, ys = xs ++ List.replicate k none

private theorem ext_refl {X} (xs : List (Option X)) : extend xs xs := ⟨0,by simp⟩

private theorem ext_cons {X} {xs ys : List (Option X)} (h : extend xs ys) (x) :
    extend (x::xs) (x::ys) := by
  obtain ⟨k,rfl⟩ := h
  exact ⟨k,rfl⟩

theorem ext_hd {X} {xs ys : List (Option X)} (h : extend xs ys) :
    ys.headD none = xs.headD none := by
  obtain ⟨k,rfl⟩ := h
  cases xs <;> cases k <;> rfl

theorem ext_tl {X} {xs ys : List (Option X)} (h : extend xs ys) :
    extend xs.tail ys.tail := by
  obtain ⟨k,rfl⟩ := h
  cases xs with
  | nil => cases k with
           | zero => exact ⟨0,rfl⟩
           | succ n => exact ⟨n,rfl⟩
  | cons x xs => exact ⟨k,rfl⟩

def related (c : Cfg Γ M.Q) (b : Cfg Γ (State M.Q d p.length)) : Prop :=
  b.state = base c.state ∧ b.head = c.head ∧ extend c.left b.left ∧ extend c.right b.right

private def move {Q : Type} (c : Cfg Γ Q) (t : Q × Option Γ × Move) : Cfg Γ Q :=
  match t.2.2 with
  | .right => ⟨t.1,t.2.1::c.left,c.right.headD none,c.right.tail⟩
  | .left => ⟨t.1,c.left.tail,c.left.headD none,t.2.1::c.right⟩

omit [DecidableEq Γ] in
private theorem step_move (M' : TM Γ) (c : Cfg Γ M'.Q) (h : ¬ M'.IsHalting c) :
    M'.step c = move c (M'.δ c.state c.head) := by
  rw [TM.step,if_neg h]
  rcases M'.δ c.state c.head with ⟨s,t,m⟩
  unfold move
  cases m <;> cases c.left <;> rfl

omit [DecidableEq Γ] in
private theorem move_rel (c : Cfg Γ M.Q) (b : Cfg Γ (State M.Q d p.length))
    (h : related M d p c b) (q : M.Q) (x : Option Γ) (m : Move) :
    related M d p (move c (q,x,m)) (move b (base q,x,m)) := by
  obtain ⟨_,_,hl,hr⟩ := h
  cases m
  · exact ⟨rfl,ext_hd hl,ext_tl hl,ext_cons hr x⟩
  · exact ⟨rfl,ext_hd hr,ext_cons hl x,ext_tl hr⟩

theorem halts_rel (c : Cfg Γ M.Q) (b : Cfg Γ (State M.Q d p.length))
    (h : related M d p c b) : (tm M inp out d p).IsHalting b ↔ M.IsHalting c := by
  simp only [TM.IsHalting,h.1,tm,base,Sum.inl.injEq]

theorem step_rel (c : Cfg Γ M.Q) (b : Cfg Γ (State M.Q d p.length))
    (h : related M d p c b) :
    related M d p (M.step c) ((tm M inp out d p).step b) := by
  have hh := halts_rel M inp out d p c b h
  by_cases halt : M.IsHalting c
  · simpa only [TM.step,if_pos halt,if_pos (hh.2 halt)] using h
  · rw [step_move M c halt,step_move (tm M inp out d p) b (mt hh.1 halt)]
    have ht : (tm M inp out d p).δ b.state b.head =
        (base (M.δ c.state c.head).1, (M.δ c.state c.head).2) := by
      rw [h.1,h.2.1]
    rw [ht]
    exact move_rel M d p c b h _ _ _

theorem run_rel (n : ℕ) (c : Cfg Γ M.Q) (b : Cfg Γ (State M.Q d p.length))
    (h : related M d p c b) :
    related M d p (M.run n c) ((tm M inp out d p).run n b) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simpa only [TM.run,Function.iterate_succ_apply'] using (step_rel M inp out d p _ _ ih)

theorem output_rel (c : Cfg Γ M.Q) (b : Cfg Γ (State M.Q d p.length))
    (h : related M d p c b) : (tm M inp out d p).output b = M.output c := by
  obtain ⟨_,hh,_,k,hr⟩ := h
  unfold TM.output
  rw [hh,hr,← List.cons_append,List.reverse_append,List.reverse_replicate]
  have hd (xs : List (Option Γ)) (n : ℕ) :
      (List.replicate n none ++ xs).dropWhile Option.isNone = xs.dropWhile Option.isNone := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,ih]
  rw [hd]

end ConstrSOSP.Hardwire


namespace ConstrSOSP.Hardwire
open CookPvsNP

variable {Γ : Type} [DecidableEq Γ] (M : TM Γ) (inp out : Bool ↪ Γ)
variable (d : ℕ) (p : List Bool)

private abbrev T := tm M inp out d p
private def cur {Q : Type} (q : Q) (l r : List (Option Γ)) : Cfg Γ Q :=
  ⟨q,l,r.headD none,r.tail⟩
private abbrev sy (e : Bool ↪ Γ) (b : Bool) := some (e b)
private def leftCur {Q : Type} (q : Q) (l r : List (Option Γ)) : Cfg Γ Q :=
  ⟨q,l.tail,l.headD none,r⟩

private theorem run_add {A : Type} (U : TM A) (n k : ℕ) (c : Cfg A U.Q) :
    U.run (n+k) c = U.run k (U.run n c) := by
  rw [Nat.add_comm]
  exact Function.iterate_add_apply _ _ _ _

private theorem run_first {A : Type} (U : TM A) (k : ℕ) (c : Cfg A U.Q) :
    U.run (k+1) c = U.run k (U.step c) := Function.iterate_succ_apply _ _ _

private theorem skip_run (h : List Bool) (hn : h ≠ []) (hk : h.length < d+1)
    (w : List Bool) (l : List (Option Γ)) :
    (T M inp out d p).run h.length (cur (skip ⟨h.length,hk⟩) l ((h++w).map (sy out))) =
      cur scan (List.replicate h.length none ++ l) (w.map (sy out)) := by
  induction h generalizing l with
  | nil => contradiction
  | cons u us ih =>
    conv_lhs => arg 2; rw [List.length_cons]
    rw [run_first (T M inp out d p) us.length]
    cases us with
    | nil =>
      cases w <;> rfl
    | cons v vs =>
      rw [show (T M inp out d p).step
          (cur (skip ⟨(u::v::vs).length,hk⟩) l (((u::v::vs)++w).map (sy out))) =
          cur (skip ⟨(v::vs).length,by simp_all;omega⟩) (none::l) (((v::vs)++w).map (sy out)) by rfl]
      rw [ih (by simp) (by simp_all;omega)]
      simp [List.replicate_succ',List.append_assoc]

private theorem scan_run (w : List Bool) (l : List (Option Γ)) :
    (T M inp out d p).run w.length (cur scan l (w.map (sy out))) =
      cur scan ((w.map (sy inp)).reverse ++ l) [] := by
  induction w generalizing l with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons,run_first]
    have hh : (T M inp out d p).step (cur scan l ((b::w).map (sy out))) =
      cur scan (sy inp b::l) (w.map (sy out)) := by
      simp [TM.step,TM.IsHalting,T,tm,cur,sy]
    rw [hh,ih]
    simp [List.append_assoc]

private theorem back_run (v : List Γ) (l r : List (Option Γ)) :
    (T M inp out d p).run v.length (leftCur back (v.map some ++ none::l) r) =
      (⟨back,l,none,(v.map some).reverse ++ r⟩ : Cfg Γ (T M inp out d p).Q) := by
  induction v generalizing r with
  | nil => rfl
  | cons a v ih =>
    rw [List.length_cons,run_first]
    have h : (T M inp out d p).step (leftCur back ((a::v).map some ++ none::l) r) =
        leftCur back (v.map some ++ none::l) (some a::r) := by
      cases v <;> rfl
    rw [h,ih]
    simp [List.append_assoc]

private theorem back_emit (j : Fin (p.length+1)) (hj : j.val = p.length) (l r : List (Option Γ)) :
    (T M inp out d p).step ⟨back,l,none,r⟩ = (T M inp out d p).step ⟨emit j,l,none,r⟩ := by
  have he : (⟨p.length,by omega⟩ : Fin (p.length+1)) = j := Fin.ext hj.symm
  change (T M inp out d p).step ⟨emit ⟨p.length,by omega⟩,l,none,r⟩ = _
  rw [he]

private theorem write_run (j : ℕ) (hj : j ≤ p.length) (a : ℕ) (r : List (Option Γ))
    (state : State M.Q d p.length) (hstate : state = emit ⟨j,by omega⟩ ∨ state = back ∧ j=p.length) :
    (T M inp out d p).run (j+1) ⟨state,List.replicate a none,none,r⟩ =
      cur (base M.q₀) (none :: List.replicate (a-j) none) ((p.take j).map (sy inp) ++ r) := by
  induction j generalizing a r state with
  | zero =>
    rcases hstate with rfl | ⟨rfl,hp⟩
    · rfl
    · simp only [TM.run,Nat.zero_add,Function.iterate_one]
      rw [back_emit M inp out d p ⟨0,by omega⟩ hp]
      rfl
  | succ j ih =>
    rw [run_first]
    have hh : (T M inp out d p).step ⟨state,List.replicate a none,none,r⟩ =
        ⟨emit ⟨j,by omega⟩,List.replicate (a-1) none,none,sy inp (p.getD j false)::r⟩ := by
      rcases hstate with rfl | ⟨rfl,hp⟩
      · cases a <;> rfl
      · rw [back_emit M inp out d p ⟨j+1,by omega⟩ hp]
        cases a <;> rfl
    rw [hh,ih (by omega) _ _ _ (Or.inl rfl)]
    have htake := List.take_succ_eq_append_getElem (by omega : j < p.length)
    have hget : p.getD j false = p[j] := by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega : j < p.length)]
    rw [hget]
    rw [htake]
    simp only [List.map_append,List.map_singleton,List.append_assoc,List.singleton_append,
      Nat.sub_sub,Nat.add_comm 1 j]

def setupTime (d n m : ℕ) := d + n + 1 + n + (m+1)

theorem setup (h w : List Bool) (hn : h ≠ []) (hd : h.length = d) :
    related M d p (M.init ((p++w).map inp))
      ((T M inp out d p).run (setupTime d w.length p.length)
        ((T M inp out d p).init ((h++w).map out))) := by
  subst d
  have hp : 0 < h.length := List.length_pos_iff.mpr hn
  have ini : (T M inp out h.length p).init ((h++w).map out) =
      cur (skip ⟨h.length,by omega⟩) [] ((h++w).map (sy out)) := by
    simp [TM.init,T,tm,cur,List.map_map,Function.comp_def]
  unfold setupTime
  rw [ini,run_add _ (h.length+w.length+1+w.length) (p.length+1),
      run_add _ (h.length+w.length+1) w.length,run_add _ (h.length+w.length) 1,run_add _ h.length w.length,
      skip_run M inp out h.length p h hn (by omega) w []]
  rw [scan_run M inp out h.length p w]
  have hnil : List.replicate h.length (none : Option Γ) = none :: List.replicate (h.length-1) none := by
    cases h <;> simp_all [List.replicate_succ]
  simp only [List.append_nil,hnil]
  let l := List.replicate (h.length-1) (none : Option Γ)
  have blank : (T M inp out h.length p).run 1
        (cur scan ((w.map (sy inp)).reverse ++ none::l) []) =
        leftCur back ((w.map (sy inp)).reverse ++ none::l) [none] := by
    cases hl : ((w.map (sy inp)).reverse ++ none::l) <;>
      simp [TM.run,TM.step,TM.IsHalting,T,tm,cur,leftCur]
  rw [blank]
  have hb := back_run M inp out h.length p ((w.map inp).reverse) l [none]
  simp only [List.length_reverse,List.length_map,List.map_reverse,List.map_map,Function.comp_def,
    List.reverse_reverse] at hb
  rw [hb]
  rw [write_run M inp out h.length p p.length (le_refl _) (h.length-1) _ back (Or.inr ⟨rfl,rfl⟩)]
  simp only [List.take_length,List.map_append] 
  let u := (p++w).map (sy inp)
  have ur : p.map (sy inp) ++ (w.map (fun x => some (inp x)) ++ [none]) = u ++ [none] := by simp [u]
  rw [ur]
  change base M.q₀ = base M.q₀ ∧ (u++[none]).headD none = _ ∧ extend [] _ ∧ extend _ (u++[none]).tail
  have e : extend u (u++[none]) := ⟨1,rfl⟩
  have hmap : (p.map inp ++ w.map inp).map some = u := by simp [u,List.map_map,Function.comp_def]
  simp only [TM.init,hmap]
  exact ⟨trivial,ext_hd e,⟨_+1, rfl⟩,ext_tl e⟩

end ConstrSOSP.Hardwire


namespace ConstrSOSP.Hardwire
open CookPvsNP QAlgorithms.LocalHamiltonian

variable {Γ : Type} [DecidableEq Γ] (M : TM Γ) (inp out : Bool ↪ Γ)
variable {q g : ℕ} (sa : Γ ≃ Fin g) (sq : M.Q ≃ Fin q)
variable (d : ℕ) (p : List Bool)

def number : State M.Q d p.length ≃ Fin (q+((d+1)+(2+(p.length+1)))) :=
  (sq.sumCongr (((Equiv.refl _).sumCongr ((finTwoEquiv.symm.sumCongr (.refl _)).trans
    finSumFinEquiv)).trans finSumFinEquiv)).trans finSumFinEquiv

def machine : MCode := WireMachine.code (tm M inp out d p) sa (number M sq d p) out

def movestr (s : ℕ) (c : Option (Fin g)) (m : Move) : List Bool :=
  encBin s ++ encBin (match c with | none => 0 | some i => i.val+1) ++ [decide (m=.right)]

def colMap (b : Option (Fin g) → List Bool) : List Bool :=
  (none::(List.finRange g).map some).flatMap b

def rows (f : Fin q → List Bool) : List Bool := (List.finRange q).flatMap f

private theorem table_generic (c : MCode) :
    encMCode c =
      (encBin c.g ++ encBin c.q ++ encBin c.q₀.val ++ encBin c.qa.val ++ encBin c.qr.val ++
      encBin c.i0.val ++ encBin c.i1.val) ++ rows (fun s => colMap (fun b =>
        movestr (c.δ s b).1.val (c.δ s b).2.1 (c.δ s b).2.2)) := by
  unfold encMCode rows colMap
  congr 1
  apply congrArg (fun f => (List.finRange c.q).flatMap f)
  funext s
  apply congrArg (fun f => (none :: (List.finRange c.g).map some).flatMap f)
  funext b
  generalize c.δ s b = t
  rcases t with ⟨x,y,z⟩; cases y <;> rfl

private theorem split_rows {m n : ℕ} (f : Fin (m+n) → List Bool) :
    rows f = rows (fun i => f (Fin.castAdd n i)) ++ rows (fun j => f (Fin.natAdd m j)) := by
  have hf {k : ℕ} (z : Fin k → List Bool) : rows z = (List.ofFn z).flatten := by
    unfold rows
    rw [List.ofFn_eq_map,List.flatMap]
  rw [hf,hf,hf,List.ofFn_add,List.flatten_append]
  rfl

private theorem lift_rows {A B : Type} {m n : ℕ} (a : A ≃ Fin m) (b : B ≃ Fin n)
    (f : A ⊕ B → List Bool) :
    rows (fun j => f (((a.sumCongr b).trans finSumFinEquiv).symm j)) =
      rows (fun i => f (.inl (a.symm i))) ++ rows (fun i => f (.inr (b.symm i))) := by
  rw [split_rows]
  simp

def stateNum (b : State M.Q d p.length) : ℕ := (number M sq d p b).val

omit [DecidableEq Γ] in
@[simp] theorem state_base (b : M.Q) : stateNum M sq d p (base b) = sq b := rfl
omit [DecidableEq Γ] in
@[simp] theorem state_skip (j : Fin (d+1)) : stateNum M sq d p (skip j) = q+j := rfl
omit [DecidableEq Γ] in
@[simp] theorem state_scan : stateNum M sq d p scan = q+(d+1) := by
  change q + (d+1 + 0) = _
  omega
omit [DecidableEq Γ] in
@[simp] theorem state_back : stateNum M sq d p back = q+(d+1)+1 := by
  change q + (d+1 + 1) = _
  omega
omit [DecidableEq Γ] in
@[simp] theorem state_emit (j : Fin (p.length+1)) :
    stateNum M sq d p (emit j) = q+(d+1)+2+j := by
  change q + (d+1 + (2+j.val)) = _
  omega

def encodeTrans (t : State M.Q d p.length × Option Γ × Move) : List Bool :=
  movestr (stateNum M sq d p t.1) (t.2.1.map sa) t.2.2

def row (s : State M.Q d p.length) : List Bool :=
  colMap fun c => encodeTrans M sa sq d p ((tm M inp out d p).δ s (c.map sa.symm))

theorem machine_rows :
    encMCode (machine M inp out sa sq d p) =
      encBin g ++ encBin (q+((d+1)+(2+(p.length+1)))) ++ encBin (q+d) ++
      encBin (sq M.qaccept) ++ encBin (sq M.qreject) ++ encBin (sa (out false)) ++
      encBin (sa (out true)) ++
      (rows (fun i => row M inp out sa sq d p (base (sq.symm i))) ++
      (rows (fun i => row M inp out sa sq d p (skip i)) ++
      ((row M inp out sa sq d p scan ++ row M inp out sa sq d p back) ++
      rows (fun i => row M inp out sa sq d p (emit i))))) := by
  let R := row M inp out sa sq d p
  have hrows : rows (fun j => R ((number M sq d p).symm j)) =
      rows (fun i => R (base (sq.symm i))) ++
      (rows (fun i => R (skip i)) ++ ((R scan ++ R back) ++ rows (fun i => R (emit i)))) := by
    unfold number
    rw [lift_rows _ _ R,lift_rows _ _ (fun x => R (.inr x)),
      lift_rows _ _ (fun x => R (.inr (.inr x)))]
    change _ ++ (_ ++ ((rows (fun i : Fin 2 => R (.inr (.inr (.inl (finTwoEquiv i)))))) ++ _)) = _
    have hh : rows (fun i : Fin 2 => R (.inr (.inr (.inl (finTwoEquiv i))))) = R scan ++ R back := by
      change R scan ++ (R back ++ []) = _
      rw [List.append_nil]
    rw [hh]
    rfl
  let pre := encBin g ++ encBin (q+((d+1)+(2+(p.length+1)))) ++ encBin (q+d) ++
      encBin (sq M.qaccept) ++ encBin (sq M.qreject) ++ encBin (sa (out false)) ++ encBin (sa (out true))
  rw [table_generic,← hrows]
  congr 1

end ConstrSOSP.Hardwire


namespace ConstrSOSP.Hardwire
open CookPvsNP

def budget (d k m : ℕ) := (m+1)^k + m+d+k+4

theorem time_bound {m d n k K : ℕ} (hK : k+1 ≤ K) :
    setupTime d n m + ((m+n)^k+k) ≤ budget d k m*(d+n+1)^K := by
  have h₁ : (m+n)^k ≤ ((m+1)*(n+1))^k := Nat.pow_le_pow_left (by nlinarith) k
  rw [Nat.mul_pow] at h₁
  have hpos : 0 < d+n+1 := by omega
  have hk' : (n+1)^k ≤ (d+n+1)^K :=
    (Nat.pow_le_pow_left (by omega) k).trans (Nat.pow_le_pow_right hpos (by omega))
  have hone : 1 ≤ (d+n+1)^K := Nat.one_le_pow K _ hpos
  have hn : n+1 ≤ (d+n+1)^K := by
    have := Nat.pow_le_pow_right hpos (by omega : 1 ≤ K)
    simpa using (le_trans (by omega : n+1 ≤ d+n+1) (by simpa using this))
  have hm := Nat.mul_le_mul_left ((m+1)^k) hk'
  have hcnt := Nat.mul_le_mul_left (m+d+k) hone
  dsimp [budget,setupTime]
  nlinarith

theorem specialize {Γ : Type} [DecidableEq Γ] (M : TM Γ) (inp out : Bool ↪ Γ)
    {g q} (sa : Γ ≃ Fin g) (sq : M.Q ≃ Fin q) (p h w v : List Bool) (hn : h ≠ [])
    (k K T : ℕ) (hK : k+1 ≤ K) (hT : budget h.length k p.length ≤ T)
    (hh : M.HaltsWithin ((p++w).length^k+k) ((p++w).map inp))
    (ho : M.output (M.run ((p++w).length^k+k) (M.init ((p++w).map inp))) = v.map (some ∘ out)) :
    RunOut K T (encMCode (machine M inp out sa sq h.length p)) (h++w) v := by
  let U := tm M inp out h.length p
  let i := setupTime h.length w.length p.length
  let j := (p++w).length^k+k
  have hrel := setup M inp out h.length p h w hn rfl
  have hr := run_rel M inp out h.length p j _ _ hrel
  have hst : U.run (i+j) (U.init ((h++w).map out)) =
      U.run j (U.run i (U.init ((h++w).map out))) := by
    unfold TM.run
    rw [Nat.add_comm]
    exact Function.iterate_add_apply _ _ _ _
  apply WireMachine.realizes U sa (number M sq h.length p) out (i+j)
  · dsimp [i,j]
    simp only [List.length_append]
    exact (time_bound hK).trans (Nat.mul_le_mul_right _ hT)
  · unfold TM.HaltsWithin
    rw [hst]
    exact (halts_rel M inp out h.length p _ _ hr).2 hh
  · rw [hst, output_rel M inp out h.length p _ _ hr]
    exact ho

end ConstrSOSP.Hardwire


namespace ConstrSOSP.WireSerial
open QAlgorithms.LocalHamiltonian OAI.ExactQuantumFactoring.BitStackProgram
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure
abbrev Word := List Bool
abbrev W := (id : Word → Word)

noncomputable def lookupP : Procedure (prodCode unaryCode W) boolCode (fun x => x.2.getD x.1 false) := by
  let slide := tail.iterateLinear 0 (by intro w; simp)
  apply (head.comp slide).congrFun
  rintro ⟨n,w⟩
  change (List.tail^[n] w).headD false = w.getD n false
  induction n generalizing w with
  | zero => cases w <;> rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,ih]
    cases w <;> simp [List.getD_eq_getElem?_getD]


private theorem ebits (n : ℕ) : encBin n = quoteBits n.bits ++ [false] := by
  unfold encBin quoteBits
  simp [List.append_assoc]

theorem encBin_length (n : ℕ) : (encBin n).length ≤ 2*n+2 := by
  rw [ebits,List.length_append,quoteBits_length]
  have hn : n.size ≤ n := Nat.size_le.2 (Nat.lt_two_pow_self)
  rw [Nat.size_eq_bits_len]
  simp only [List.length_cons,List.length_nil]
  omega

noncomputable def encP : Procedure unaryCode W (fun i => encBin i) := by
  let n := unaryToBits
  let z := constant unaryCode W [false]
  exact (n.pair z).result (by intro i; simp [prodCode,pairBits,ebits])

noncomputable def addP {α : Type} {a : α → Word} {f g : α → Word}
    (P : Procedure a W f) (Q : Procedure a W g) : Procedure a W (fun i => f i ++ g i) :=
  append.comp (P.pair Q)

def repeatW : ℕ → Word → Word
  | 0,_ => []
  | k+1,w => w ++ repeatW k w

noncomputable def repeatP (k : ℕ) : Procedure W W (repeatW k) := by
  induction k with
  | zero => exact constant W W []
  | succ k ih => exact addP (identity W) ih

theorem repeat_len (k : ℕ) (w : Word) : (repeatW k w).length = k*w.length := by
  induction k with
  | zero => simp [repeatW]
  | succ k ih => simp [repeatW,ih,Nat.succ_mul,Nat.add_comm]

abbrev indexAcc := prodCode unaryCode W
def appendRow (f : ℕ → Bool → Word) (b : Bool) (s : ℕ × Word) := (s.1+1,s.2++f s.1 b)

private noncomputable def appendP {f : ℕ → Bool → Word} (b : Bool)
    (P : Procedure unaryCode W (fun n => f n b)) : Procedure indexAcc indexAcc (appendRow f b) := by
  let i := first unaryCode W
  exact (unarySuccessor.comp i).pair (addP (second unaryCode W) (P.comp i))

private theorem iterate_len (f : ℕ → Bool → Word) (A : ℕ) (hf : ∀ n b, (f n b).length ≤ A*(n+1))
    (w : Word) (n : ℕ) (s : Word) :
    let z := w.foldl (bitAction (appendRow f false) (appendRow f true)) (n,s)
    z.1=n+w.length ∧ z.2.length ≤ s.length+w.length*A*(n+w.length+1) := by
  induction w generalizing n s with
  | nil => simp
  | cons b w ih =>
    have hnext : bitAction (appendRow f false) (appendRow f true) (n,s) b = (n+1,s++f n b) := by
      cases b <;> rfl
    simp only [List.foldl_cons,hnext,List.length_cons]
    obtain ⟨h₁,h₂⟩ := ih (n+1) (s++f n b)
    rw [List.length_append] at h₂
    exact ⟨by omega,by nlinarith [hf n b]⟩

def rowsOut (f : ℕ → Bool → Word) (n : ℕ) (w : Word) : Word :=
  (w.foldl (bitAction (appendRow f false) (appendRow f true)) (n,[])).2

noncomputable def rowsP (f : ℕ → Bool → Word) (n A : ℕ) (P : ∀ b, Procedure unaryCode W (fun j => f j b))
    (hf : ∀ j b, (f j b).length ≤ A*(j+1)) : Procedure W W (rowsOut f n) := by
  let run := foldBits (appendP false (P false)) (appendP true (P true))
    (Polynomial.C (A+4)*(Polynomial.X+1)^2) (by
      intro w a i
      have hx := iterate_len f A hf (w.take i) a.1 a.2
      dsimp only at hx
      rcases hx with ⟨h₁,h₂⟩
      simp only [indexAcc,prodCode,pairBits_length,unaryCode,List.length_replicate,id_eq,
        Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,
        Polynomial.eval_one,h₁]
      have hl : (w.take i).length ≤ w.length := by simp
      let t := w.length + (2*a.1 + a.2.length + 1)
      have harg : a.1+(w.take i).length+1 ≤ t+1 := by dsimp [t];omega
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul_right A (hl.trans (by dsimp [t];omega : w.length ≤ t+1))) harg
      dsimp [t] at hmul
      nlinarith)
  exact (second unaryCode W).comp (run.comp ((identity W).pair (constant W indexAcc (n,[]))))

end ConstrSOSP.WireSerial


namespace ConstrSOSP.Hardwire
open CookPvsNP QAlgorithms.LocalHamiltonian WireSerial
open OAI.ExactQuantumFactoring.BitStackProgram OAI.ExactQuantumFactoring.BitStackProgram.Procedure

private theorem flat_repeat {X : Type} (xs : List X) (w : Word) :
    xs.flatMap (fun _ => w) = repeatW xs.length w := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.flatMap_cons,List.length_cons,ih,repeatW]

private theorem col_repeat (g : ℕ) (w : Word) : colMap (g:=g) (fun _ => w) = repeatW (g+1) w := by
  unfold colMap
  rw [flat_repeat]
  simp

private theorem rows_cons {n : ℕ} (f : Fin (n+1) → Word) :
    rows f = f 0 ++ rows (fun i : Fin n => f i.succ) := by
  simp [rows,List.finRange_succ,List.flatMap_map]

theorem rowsOut_eq (f : ℕ → Bool → Word) (n : ℕ) (w : Word) :
    rowsOut f n w = rows (fun i : Fin w.length => f (n+i.val) w[i.val]) := by
  have hh (v : Word) (n : ℕ) (s : Word) :
      (v.foldl (bitAction (appendRow f false) (appendRow f true)) (n,s)).2 =
      s ++ rows (fun i : Fin v.length => f (n+i.val) v[i.val]) := by
    induction v generalizing n s with
    | nil => simp [rows]
    | cons b v ih =>
      have hb : bitAction (appendRow f false) (appendRow f true) (n,s) b = (n+1,s++f n b) := by
        cases b <;> rfl
      rw [List.foldl_cons,hb,ih,rows_cons (n:=v.length)]
      simp [List.append_assoc]
      apply congrArg (fun z => rows z)
      funext i
      congr 1
      omega
  simpa [rowsOut] using hh w n []

variable {Γ : Type} [DecidableEq Γ] (M : TM Γ) (inp out : Bool ↪ Γ)
variable {q g : ℕ} (sa : Γ ≃ Fin g) (sq : M.Q ≃ Fin q)
variable (d : ℕ) (p : Word)

abbrev offset (q d : ℕ) := q+(d+1)+2

private def baseWord : Word :=
  rows fun i => row M inp out sa sq d [] (base (sq.symm i))

private def skipWord : Word :=
  rows fun i => row M inp out sa sq d [] (skip i)

private def backTail := ((List.finRange g).map some).flatMap (fun c =>
  movestr (q+(d+1)+1) c .left)

private def zeroWord : Word := movestr (sq M.q₀) (none : Option (Fin g)) .right

private def entry (j : ℕ) (b : Bool) := movestr j (some (sa (inp b))) .left

private def previous : Word :=
  match p.length with
  | 0 => zeroWord (g:=g) M sq
  | k+1 => entry inp sa (offset q d+k) (p.getD k false)

omit [DecidableEq Γ] in
private theorem put_word (j : Fin (p.length+1)) :
    encodeTrans M sa sq d p (put M inp d p j) =
      match j.val with
      | 0 => zeroWord (g:=g) M sq
      | k+1 => entry inp sa (offset q d+k) (p.getD k false) := by
  rcases j with ⟨i,hi⟩
  cases i <;> simp [put,encodeTrans,zeroWord,entry,offset]

private theorem emit_word (j : Fin (p.length+1)) :
    row M inp out sa sq d p (emit j) =
      repeatW (g+1)
        (match j.val with
         | 0 => zeroWord (g:=g) M sq
         | k+1 => entry inp sa (offset q d+k) (p.getD k false)) := by
  change colMap (fun _ => encodeTrans M sa sq d p (put M inp d p j)) = _
  rw [put_word,col_repeat]

private theorem back_word :
    row M inp out sa sq d p back = previous M inp sa sq d p ++ backTail (g:=g) (q:=q) d := by
  unfold row colMap
  simp only [List.flatMap_cons]
  congr 1
  · exact put_word M inp sa sq d p ⟨p.length,by omega⟩
  · unfold backTail
    rw [List.flatMap_map,List.flatMap_map]
    apply congrArg (fun f => (List.finRange g).flatMap f)
    funext c
    simp [encodeTrans,back,Function.comp_def,stateNum,number,finTwoEquiv,Nat.add_assoc]

private theorem static_base (b : M.Q) :
    row M inp out sa sq d p (base b) = row M inp out sa sq d [] (base b) := rfl

private theorem static_skip (j : Fin (d+1)) :
    row M inp out sa sq d p (skip j) = row M inp out sa sq d [] (skip j) := by
  apply congrArg (fun f => colMap f)
  funext c
  rcases j with ⟨n,hn⟩
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

private theorem static_scan :
    row M inp out sa sq d p scan = row M inp out sa sq d [] scan := by
  apply congrArg (fun f => colMap f)
  funext c
  cases c <;> rfl

private theorem emit_table :
    rows (fun i => row M inp out sa sq d p (emit i)) =
      repeatW (g+1) (zeroWord (g:=g) M sq) ++
      rowsOut (fun n b => repeatW (g+1) (entry inp sa n b)) (offset q d) p := by
  rw [rows_cons,rowsOut_eq]
  simp only [emit_word]
  congr 1
  apply congrArg (fun f => rows f)
  funext i
  change repeatW _ (entry inp sa _ (p.getD i.val false)) = _
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i.isLt]
  rfl


private theorem fold_machine :
    encMCode (machine M inp out sa sq d p) =
      encBin g ++ encBin (q+((d+1)+(2+(p.length+1)))) ++
      (encBin (q+d) ++ encBin (sq M.qaccept) ++ encBin (sq M.qreject) ++ encBin (sa (out false)) ++
      encBin (sa (out true)) ++ baseWord M inp out sa sq d ++ skipWord M inp out sa sq d ++
      row M inp out sa sq d [] scan) ++ previous M inp sa sq d p ++
      (backTail (g:=g) (q:=q) d ++ repeatW (g+1) (zeroWord (g:=g) M sq)) ++
      rowsOut (fun n b => repeatW (g+1) (entry inp sa n b)) (offset q d) p := by
  rw [machine_rows,emit_table,back_word,static_scan]
  simp only [static_skip M inp out sa sq d p,static_base M inp out sa sq d p]
  simp only [baseWord,skipWord,List.append_assoc]

private def entrySuffix (b : Bool) := encBin ((sa (inp b)).val+1) ++ [false]

omit [DecidableEq Γ] in
private theorem entry_split (n : ℕ) (b : Bool) :
    entry inp sa n b = encBin n ++ entrySuffix inp sa b := by
  simp [entry,entrySuffix,movestr,List.append_assoc]

private noncomputable def entryP (b : Bool) : Procedure unaryCode W (fun n => entry inp sa n b) := by
  exact (addP encP (constant unaryCode W (entrySuffix inp sa b))).congrFun (fun n => (entry_split inp sa n b).symm)

private noncomputable def plusConst (k : ℕ) : Procedure W unaryCode (fun w => k+w.length) :=
  unaryAdd.comp ((constant W unaryCode k).pair length)

private noncomputable def previousP : Procedure W W (previous M inp sa sq d) := by
  let k := unaryPred.comp length
  let pos := unaryAdd.comp ((constant W unaryCode (offset q d)).pair k)
  let b := lookupP.comp (k.pair (identity W))
  let ent := conditional b ((entryP inp sa true).comp pos) ((entryP inp sa false).comp pos)
  apply (conditional isEmpty (constant W W (zeroWord (g:=g) M sq)) ent).congrFun
  intro w
  change (if w.isEmpty then _ else if w.getD (w.length-1) false then _ else _) = _
  by_cases h : w.length=0
  · have hw := List.length_eq_zero_iff.mp h
    subst w
    rfl
  · have he : w.isEmpty = false := by cases w <;> simp_all
    cases hl : w.length with
    | zero => contradiction
    | succ l =>
      dsimp only [Function.comp_apply,id_eq,previous]
      simp only [he,Bool.false_eq_true,if_false,hl,Nat.add_sub_cancel]
      cases hb : w.getD l false <;> rfl

private noncomputable def emitP : Procedure W W (rowsOut (fun n b => repeatW (g+1) (entry inp sa n b)) (offset q d)) := by
  let u := (entrySuffix inp sa true).length+(entrySuffix inp sa false).length
  apply rowsP _ _ ((g+1)*(u+4)) (fun b => (repeatP (g+1)).comp (entryP inp sa b))
  intro n b
  dsimp only [Function.comp_apply]
  rw [repeat_len,entry_split,List.length_append]
  have hs : (entrySuffix inp sa b).length ≤ u := by cases b <;> dsimp [u] <;> omega
  have h := encBin_length n
  calc
    _ ≤ (g+1)*((u+4)*(n+1)) := Nat.mul_le_mul_left _ (by nlinarith)
    _ = _ := by ring

noncomputable def machineP : Procedure W W (fun w => encMCode (machine M inp out sa sq d w)) := by
  let a := (encP.comp (plusConst (q+(d+1)+2+1)))
  let mid := encBin (q+d) ++ encBin (sq M.qaccept) ++ encBin (sq M.qreject) ++ encBin (sa (out false)) ++
      encBin (sa (out true)) ++ baseWord M inp out sa sq d ++ skipWord M inp out sa sq d ++
      row M inp out sa sq d [] scan
  let z := backTail (g:=g) (q:=q) d ++ repeatW (g+1) (zeroWord (g:=g) M sq)
  let t := addP (addP (constant W W (encBin g)) a) (constant W W mid)
  let u := addP (addP t (previousP M inp sa sq d)) (constant W W z)
  apply (addP u (emitP (q:=q) inp sa d)).congrFun
  intro w
  rw [fold_machine]
  change encBin g ++ encBin ((q+(d+1)+2+1)+w.length) ++ mid ++ _ ++ z ++ _ = _
  rw [show (q+(d+1)+2+1)+w.length = q+((d+1)+(2+(w.length+1))) by omega]

end ConstrSOSP.Hardwire


namespace ConstrSOSP.Hardwire
open CookPvsNP QAlgorithms.LocalHamiltonian WireSerial
open OAI.ExactQuantumFactoring.BitStackProgram OAI.ExactQuantumFactoring.BitStackProgram.Procedure

noncomputable def powerP (k : ℕ) : Procedure W unaryCode (fun w => (w.length+1)^k) := by
  induction k with
  | zero => exact (constant W unaryCode 1).congrFun (by intro w; simp)
  | succ k ih => exact (unaryMul.comp (ih.pair (unarySuccessor.comp length))).congrFun (by intro w; simp [pow_succ])

noncomputable def budgetP (d k : ℕ) : Procedure W unaryCode (fun w => budget d k w.length) := by
  let dyn := unaryAdd.comp ((powerP k).pair length)
  exact (unaryAdd.comp (dyn.pair (constant W unaryCode (d+k+4)))).congrFun (by
    intro w; dsimp only [Function.comp_apply,budget];omega)

def tripleBudget (d k₀ k₁ k₂ m : ℕ) := budget d k₀ m + budget d k₁ m + budget d k₂ m

noncomputable def tripleBudgetP (d k₀ k₁ k₂ : ℕ) :
    Procedure W unaryCode (fun w => tripleBudget d k₀ k₁ k₂ w.length) :=
  unaryAdd.comp ((unaryAdd.comp ((budgetP d k₀).pair (budgetP d k₁))).pair (budgetP d k₂))

theorem realizer (h : Word) (hn : h ≠ []) (f : Word → Word) (hf : PolyTimeComputable f) :
    ∃ (k : ℕ) (code : Word → Word), Nonempty (Procedure W W code) ∧
      ∀ (p w : Word) (K T : ℕ), k+1 ≤ K → budget h.length k p.length ≤ T →
        RunOut K T (code p) (h++w) (f (p++w)) := by
  classical
  obtain ⟨Γ,hΓ,inp,out,M,k,hm⟩ := hf
  let _ : Fintype Γ := hΓ
  let sa := Fintype.equivFin Γ
  let sq := Fintype.equivFin M.Q
  refine ⟨k,(fun p => encMCode (machine M inp out sa sq h.length p)),?_,?_⟩
  · exact ⟨machineP M inp out sa sq h.length⟩
  · intro p w K T hK hT
    exact specialize M inp out sa sq p h w (f (p++w)) hn k K T hK hT (hm _).1 (hm _).2

end ConstrSOSP.Hardwire
end

section
namespace ConstrSOSP.HardComplete
open OAI.ExactQuantumFactoring.BitStackProgram Procedure CircuitEngine HardEnd
open QAlgorithms.LocalHamiltonian
abbrev Word := List Bool
def MachineBound (F : Word → Word) (k : ℕ) (code : Word → Word) (bound : Word → ℕ) :=
  ∀ (p w : Word) (K T : ℕ), k ≤ K → bound p ≤ T → RunOut K T (code p) (encBin 2 ++ w) (F (p ++ w))
def HasMachine (F : Word → Word) := ∃ (k : ℕ) (code : Word → Word) (bound : Word → ℕ),
  Nonempty (Procedure HardEncode.EW HardEncode.EW code) ∧ Nonempty (Procedure HardEncode.EW unaryCode bound) ∧ MachineBound F k code bound

theorem finish (makeMachine : ∀ F, CookPvsNP.PolyTimeComputable F → HasMachine F) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
      ∃ (red : Word → Word) (dec : List TagInput.Sym → Word),
        CookPvsNP.PolyTimeComputable red ∧ CookPvsNP.PolyTimeComputable dec ∧
        (∀ s, Iter.valid s → (InteriorSospBox K).valid (red s) ∧
          ∀ t, (InteriorSospBox K).answer (red s) t →
            Iter.answer s (dec (s.map (some ∘ Sum.inl) ++ none :: t.map (some ∘ Sum.inr)))) ∧
        ∀ C : Circuit, C.WF → 1 < C.app 1 → 10^40 ≤ gridN C.n →
          ∃ (T : ℕ) (cf cg ch : Word), red (encCircuit C) =
            encInst (epsF (gridN C.n)) (sqrtEpsF (gridN C.n)) T cf cg ch ∧
            Correct K C ⟨T,cf,cg,ch⟩ := by
  obtain ⟨F,G,H,hf,hg,hh,correct⟩ := WireEvals.evaluators
  obtain ⟨kf,cf,bf,⟨cpf⟩,⟨bpf⟩,rf⟩ := makeMachine F hf
  obtain ⟨kg,cg,bg,⟨cpg⟩,⟨bpg⟩,rg⟩ := makeMachine G hg
  obtain ⟨kh,ch,bh,⟨cph⟩,⟨bph⟩,rh⟩ := makeMachine H hh
  refine ⟨kf+kg+kh,?_⟩
  intro K hK
  let make := fun c : HardEnd.Good =>
    let p := encCircuit c.1
    (⟨bf p+bg p+bh p,cf p,cg p,ch p⟩ : Codes)
  let P := fun c : HardEnd.Good => encCircuit c.1
  have timeCode : Nonempty (Procedure circuitCode unaryCode (fun c => (make c).T)) := by
    exact ⟨((unaryAdd.comp ((unaryAdd.comp (bpf.pair bpg)).pair bph)).precompose P)⟩
  obtain ⟨red,poly,write⟩ := HardEncode.encode make timeCode ⟨cpf.precompose P⟩ ⟨cpg.precompose P⟩ ⟨cph.precompose P⟩
  have works (c : HardEnd.Good) : Total K (make c) ∧ Correct K c.1 (make c) := by
    apply WireEvals.support K c (make c) F G H
    · intro w; exact rf _ w K _ (by omega) (by dsimp [make]; omega)
    · intro w; exact rg _ w K _ (by omega) (by dsimp [make]; omega)
    · intro w; exact rh _ w K _ (by omega) (by dsimp [make]; omega)
    · exact correct c
  obtain ⟨dec,decP,redok,large⟩ := assembled K make red poly write (fun c => (works c).1) (fun c => (works c).2)
    (fun c h1 hn z h => (frame_sosp_groupX c.1 c.2 h1 hn z h).2)
  exact ⟨red,dec,poly,decP,redok,large⟩
end ConstrSOSP.HardComplete
end

open ConstrSOSP QAlgorithms.LocalHamiltonian in
theorem solution :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
      ∃ (red : List Bool → List Bool) (dec : List (Option (Bool ⊕ Bool)) → List Bool),
        CookPvsNP.PolyTimeComputable red ∧ CookPvsNP.PolyTimeComputable dec ∧
        (∀ s, Iter.valid s → (InteriorSospBox K).valid (red s) ∧
          ∀ t, (InteriorSospBox K).answer (red s) t →
            Iter.answer s (dec (s.map (some ∘ Sum.inl) ++ none :: t.map (some ∘ Sum.inr)))) ∧
        ∀ C : Circuit, C.WF → 1 < C.app 1 → 10 ^ 40 ≤ gridN C.n →
          ∃ (T : ℕ) (cf cg cH : List Bool),
            red (encCircuit C) =
              encInst (epsF (gridN C.n)) (sqrtEpsF (gridN C.n)) T cf cg cH ∧
            ∀ x : Fin 2 → ℚ, (fun i => (x i : ℝ)) ∈ Poly boxA boxB →
              ∀ (v : ℚ) (g : Fin 2 → ℚ) (H : Fin 2 → Fin 2 → ℚ), Evals K T cf cg cH x v g H →
                (v : ℝ) = Fnorm C (fun i => (x i : ℝ)) ∧
                (∀ i, (g i : ℝ) = gradVec (Fnorm C) (fun i => (x i : ℝ)) i) ∧
                ∀ i j, (H i j : ℝ) = hessMat (Fnorm C) (fun i => (x i : ℝ)) i j := by
  apply HardComplete.finish
  intro f hf
  obtain ⟨k,code,hc,hr⟩ := Hardwire.realizer (encBin 2) (by decide) f hf
  exact ⟨k+1,code,(fun p => Hardwire.budget (encBin 2).length k p.length),hc,
    ⟨Hardwire.budgetP (encBin 2).length k⟩,hr⟩

#print axioms solution
