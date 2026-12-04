-- Prove2me | solution 1 for VHC.YoungControl.vertex_rankings_encoding_polytime
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-04T01:05:37.463837+00:00
-- url     : https://prove2.me/submissions/cf3c0de4-afd3-473f-ac09-283c1d71748b

import Definitions.hex_69.hex_ed.Def_VHC_YoungGraphElection
import Theorems.hex_1a.hex_6b.Thm_CookPvsNP_stack_basic_macros
import Theorems.hex_bc.hex_7b.Thm_CookPvsNP_stack_copy
import Definitions.hex_cc.hex_95.Def_CookPvsNP_StackProgram
import Definitions.hex_dc.hex_7d.Def_VHC_Elections
import Theorems.hex_e4.hex_0f.Thm_CookPvsNP_stack_transfer
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Theorems.hex_10.hex_71.Thm_CookPvsNP_stack_program_polytime
import Theorems.hex_87.hex_40.Thm_CookPvsNP_polynomial_absorb
import Definitions.hex_1e.hex_6f.Def_VHC_IndependentMemberAdd


namespace VHC.StackFrame
open CookPvsNP
variable {L K A : Type}

/-- Run a stack program on the right register bank, preserving the left bank. -/
def right : StackProg K A → StackProg (L ⊕ K) A
  | .act f => .act fun h => Sum.elim (fun _ => .keep) (f (fun k => h (.inr k)))
  | .seq p q => .seq (right p) (right q)
  | .branch c p q => .branch (fun h => c (fun k => h (.inr k))) (right p) (right q)
  | .loop c p => .loop (fun h => c (fun k => h (.inr k))) (right p)

theorem right_exec (bank : L → List A) {p : StackProg K A} {s t : K → List A} {n : ℕ}
    (run : p.Exec s t n) : (right p).Exec (Sum.elim bank s) (Sum.elim bank t) n := by
  induction run with
  | act f s =>
    let g := fun (h : L ⊕ K → Option A) => Sum.elim (fun _ : L => StackAct.keep) (f (fun k => h (.inr k)))
    change (StackProg.act g).Exec (Sum.elim bank s) (Sum.elim bank (StackProg.applyAct f s)) 1
    convert StackProg.Exec.act g (Sum.elim bank s) using 1
    funext j; cases j <;> rfl
  | seq _ _ ih jh => exact .seq ih jh
  | branchTrue h _ ih => exact .branchTrue h ih
  | branchFalse h _ ih => exact .branchFalse h ih
  | loopFalse h => exact .loopFalse h
  | loopTrue h _ _ ih jh => exact .loopTrue h ih jh

/-- Run a stack program on the left register bank, preserving the left bank. -/
def left : StackProg K A → StackProg (K ⊕ L) A
  | .act f => .act fun h => Sum.elim (f (fun k => h (.inl k))) (fun _ => .keep)
  | .seq p q => .seq (left p) (left q)
  | .branch c p q => .branch (fun h => c (fun k => h (.inl k))) (left p) (left q)
  | .loop c p => .loop (fun h => c (fun k => h (.inl k))) (left p)

theorem left_exec (bank : L → List A) {p : StackProg K A} {s t : K → List A} {n : ℕ}
    (run : p.Exec s t n) : (left p).Exec (Sum.elim s bank) (Sum.elim t bank) n := by
  induction run with
  | act f s =>
    let g := fun (h : K ⊕ L → Option A) => Sum.elim (f (fun k => h (.inl k))) (fun _ : L => StackAct.keep)
    change (StackProg.act g).Exec (Sum.elim s bank) (Sum.elim (StackProg.applyAct f s) bank) 1
    convert StackProg.Exec.act g (Sum.elim s bank) using 1
    funext j; cases j <;> rfl
  | seq _ _ ih jh => exact .seq ih jh
  | branchTrue h _ ih => exact .branchTrue h ih
  | branchFalse h _ ih => exact .branchFalse h ih
  | loopFalse h => exact .loopFalse h
  | loopTrue h _ _ ih jh => exact .loopTrue h ih jh

theorem final_unique {K A : Type} {p : StackProg K A} {s t : K → List A} {n : ℕ}
    (h : p.Exec s t n) : ∀ {u m}, p.Exec s u m → t = u := by
  induction h with
  | act => intro u m hu; cases hu; rfl
  | seq _ _ ih₁ ih₂ =>
    intro u m hu
    cases hu with
    | seq h₁ h₂ => cases ih₁ h₁; exact ih₂ h₂
  | branchTrue test _ ih =>
    intro u m hu
    cases hu with
    | branchTrue _ h => exact ih h
    | branchFalse bad _ => simp_all
  | branchFalse test _ ih =>
    intro u m hu
    cases hu with
    | branchTrue bad _ => simp_all
    | branchFalse _ h => exact ih h
  | loopFalse test =>
    intro u m hu
    cases hu with
    | loopFalse => rfl
    | loopTrue bad _ _ => simp_all
  | loopTrue test _ _ ih₁ ih₂ =>
    intro u m hu
    cases hu with
    | loopFalse bad => simp_all
    | loopTrue _ h₁ h₂ => cases ih₁ h₁; exact ih₂ h₂

end VHC.StackFrame



namespace VHC.YoungControl.RotatedInterval
open CookPvsNP

inductive Cell where | count | high | tmp | output
  deriving DecidableEq
open Cell

instance : Fintype Cell where
  elems := {count,high,tmp,output}
  complete := by intro j; cases j <;> simp

def store (n hi : ℕ) (acc : List Sym) : Cell → List Sym
  | .count => Code.code n | .high => Code.code hi | .tmp => [] | .output => acc

def payload (xs : List ℕ) := xs.flatMap (fun a => Sym.cons :: Code.code a)
def interval (b n : ℕ) := (List.range n).map (b + ·)

private def decBoth (_ : Cell → Option Sym) (j : Cell) : StackAct Sym :=
  if j=count ∨ j=high then .pop else .keep

private def body : StackProg Cell Sym :=
  .seq (.act decBoth) (.seq (copyProg high output tmp) (pushProg output .cons))

private def test (h : Cell → Option Sym) := decide (h count = some .one)
def emit : StackProg Cell Sym := .loop test body

private theorem body_exec (n h : ℕ) (acc : List Sym) :
    body.Exec (store (n+1) (h+1) acc) (store n h (.cons :: (Code.code h ++ acc))) (6*h+13) := by
  have dec : (StackProg.act decBoth).Exec (store (n+1) (h+1) acc) (store n h acc) 1 := by
    convert StackProg.Exec.act decBoth (store (n+1) (h+1) acc) using 1
    funext j; cases j <;> simp [StackProg.applyAct,decBoth,StackAct.apply,store,Code.code,List.replicate_succ]
  have cp := stack_copy high output tmp (by decide) (by decide) (by decide) (store n h acc) rfl
  have e : Function.update (store n h acc) output (store n h acc high ++ store n h acc output) =
      store n h (Code.code h ++ acc) := by funext j; cases j <;> rfl
  rw [e] at cp
  have push := (stack_basic_macros output (store n h (Code.code h ++ acc))).1 Sym.cons
  have ep : Function.update (store n h (Code.code h ++ acc)) output (.cons :: (Code.code h ++ acc)) =
      store n h (.cons :: (Code.code h ++ acc)) := by funext j; cases j <;> rfl
  change (pushProg output Sym.cons).Exec _ (Function.update _ output (.cons :: (Code.code h ++ acc))) 1 at push
  rw [ep] at push
  have len : (store n h acc high).length = h+1 := by simp [store,Code.code]
  rw [len] at cp
  rw [show 6*h+13 = 1+1+(6*(h+1)+3+1+1) by omega]
  exact .seq dec (.seq cp push)

theorem emit_exec (b n : ℕ) (acc : List Sym) :
    ∃ t ≤ (6*(b+n)+15)*n+1, emit.Exec (store n (b+n) acc)
        (store 0 b (payload (interval b n) ++ acc)) t := by
  induction n generalizing acc with
  | zero => exact ⟨1,by simp,.loopFalse (by rfl)⟩
  | succ n ih =>
    let next := Sym.cons :: (Code.code (b+n) ++ acc)
    obtain ⟨t,ht,run⟩ := ih next
    have r := StackProg.Exec.loopTrue (test := test)
      (show test (fun j => (store (n+1) (b+n+1) acc j).head?) = true by
        simp [test,store,Code.code,List.replicate_succ])
      (body_exec n (b+n) acc) run
    refine ⟨1+(6*(b+n)+13)+1+t,?_,?_⟩
    · have h := Nat.mul_le_mul_right n (show 6*(b+n)+15 ≤ 6*(b+(n+1))+15 by omega)
      rw [Nat.mul_succ] <;> omega
    · simpa [emit,next,interval,payload,List.range_succ,List.append_assoc,Nat.add_assoc] using r

theorem rotated (N s c : ℕ) (hs : s ≤ N) (hc : 2 ≤ c) :
    cloneBlock N s c = interval (2+(c-2)*N+s) (N-s) ++ interval (2+(c-2)*N) s := by
  let b := 2+(c-2)*N
  have split : List.range N = List.range s ++ (List.range (N-s)).map (s + ·) := by
    simpa [Nat.add_sub_of_le hs] using (List.range_add (n := s) (m := N-s))
  rw [cloneBlock,if_neg (by omega),List.rotate_eq_drop_append_take (by simpa using hs),split]
  simp [interval,Function.comp_def,Nat.add_assoc]

private abbrev Reg := Bool ⊕ Cell

private def swap : Reg → Reg
  | .inl false => .inr count | .inl true => .inr high
  | .inr .count => .inl false | .inr .high => .inl true
  | .inr j => .inr j

private theorem swap_swap (j : Reg) : swap (swap j) = j := by
  rcases j with j | j <;> cases j <;> rfl

private def switched : StackProg Reg Sym → StackProg Reg Sym
  | .act f => .act (fun h j => f (h ∘ swap) (swap j))
  | .seq p q => .seq (switched p) (switched q)
  | .branch c p q => .branch (fun h => c (h ∘ swap)) (switched p) (switched q)
  | .loop c p => .loop (fun h => c (h ∘ swap)) (switched p)

private theorem switched_exec {p : StackProg Reg Sym} {s t : Reg → List Sym} {n : ℕ}
    (run : p.Exec s t n) : (switched p).Exec (s ∘ swap) (t ∘ swap) n := by
  induction run with
  | act f s =>
    unfold switched
    convert StackProg.Exec.act (fun h j => f (h ∘ swap) (swap j)) (s ∘ swap) using 1
    funext j
    simp [StackProg.applyAct,Function.comp_def,swap_swap]
  | seq _ _ ih jh => exact .seq ih jh
  | branchTrue h _ ih => exact .branchTrue (by simpa [Function.comp_def,swap_swap] using h) ih
  | branchFalse h _ ih => exact .branchFalse (by simpa [Function.comp_def,swap_swap] using h) ih
  | loopFalse h => exact .loopFalse (by simpa [Function.comp_def,swap_swap] using h)
  | loopTrue h _ _ ih jh => exact .loopTrue (by simpa [Function.comp_def,swap_swap] using h) ih jh

private def bank (n h : ℕ) (j : Bool) := if j then Code.code h else Code.code n

def blockMachine : StackProg (Bool ⊕ Cell) Sym :=
  .seq (StackFrame.right emit) (switched (StackFrame.right emit))

/-- With its two unary interval descriptors loaded, the same finite program emits
every cyclic block, leaving the supplied output suffix intact. -/
theorem block_exec (N s c : ℕ) (hs : s ≤ N) (hc : 2 ≤ c) (acc : List Sym) :
    let b := 2+(c-2)*N
    ∃ t ≤ (6*(b+N)+15)*N+3, ∃ dst,
      blockMachine.Exec (Sum.elim (bank (N-s) (b+N)) (store s (b+s) acc)) dst t ∧
      dst (.inr output) = payload (cloneBlock N s c) ++ acc := by
  intro b
  let lo := payload (interval b s) ++ acc
  obtain ⟨t,ht,r⟩ := emit_exec b s acc
  obtain ⟨u,hu,q⟩ := emit_exec (b+s) (N-s) lo
  have L := StackFrame.right_exec (bank (N-s) (b+N)) r
  have R := switched_exec (StackFrame.right_exec (bank 0 b) q)
  have he : (Sum.elim (bank 0 b) (store (N-s) (b+s+(N-s)) lo) ∘ swap) =
      Sum.elim (bank (N-s) (b+N)) (store 0 b lo) := by
    have eq : b+s+(N-s) = b+N := by omega
    rw [eq]; funext j; rcases j with j | j <;> cases j <;> rfl
  rw [he] at R
  have run := StackProg.Exec.seq L R
  refine ⟨t+1+u,?_,_,run,?_⟩
  · have h := Nat.mul_le_mul_right s (show 6*(b+s)+15 ≤ 6*(b+N)+15 by omega)
    rw [show b+s+(N-s) = b+N by omega] at hu
    have eq : (6*(b+N)+15)*s + (6*(b+N)+15)*(N-s) = (6*(b+N)+15)*N := by
      rw [← Nat.mul_add,show s+(N-s)=N by omega]
    omega
  · rw [rotated N s c hs hc]
    simp [Function.comp_def,swap,store,payload,lo,b,List.append_assoc]

end VHC.YoungControl.RotatedInterval


namespace VHC.UnaryCompare
open CookPvsNP
variable {K : Type} [DecidableEq K]

-- The two operand stacks begin with unary fields. All remaining data are arbitrary.
def fields (i j : K) (base : K → List Sym) (s t : List Sym) (k : K) :=
  if k = i then s else if k = j then t else base k

def digits (n : ℕ) (s : List Sym) := List.replicate n Sym.one ++ .stop :: s

def syncTest (i j : K) (h : K → Option Sym) : Bool :=
  decide (h i = some .one ∧ h j = some .one)

def sync (i j : K) : StackProg K Sym :=
  .loop (syncTest i j) (.act (fun _ k => if k = i ∨ k = j then .pop else .keep))

private theorem digits_succ (n : ℕ) (s : List Sym) : digits (n+1) s = .one :: digits n s := by
  simp [digits,List.replicate_succ]

private theorem pop_both (i j : K) (hd : i ≠ j) (base : K → List Sym) (s t : List Sym) :
    StackProg.applyAct (fun (_ : K → Option Sym) k => if k = i ∨ k = j then .pop else .keep)
      (fields i j base (.one::s) (.one::t)) = fields i j base s t := by
  funext k
  by_cases h : k = i <;> by_cases h' : k = j <;>
    simp_all [fields,StackProg.applyAct,StackAct.apply]

theorem sync_exec (i j : K) (hd : i ≠ j) (base : K → List Sym)
    (n m : ℕ) (s t : List Sym) :
    StackProg.Exec (sync i j) (fields i j base (digits n s) (digits m t))
      (fields i j base (digits (n-m) s) (digits (m-n) t)) (3*min n m+1) := by
  induction n generalizing m with
  | zero =>
    simpa [sync] using (StackProg.Exec.loopFalse (test := syncTest i j)
      (p := .act (fun _ k => if k = i ∨ k = j then .pop else .keep))
      (s := fields i j base (digits 0 s) (digits m t)) (by simp [syncTest,fields,digits]))
  | succ n ih =>
    cases m with
    | zero =>
      simpa [sync] using (StackProg.Exec.loopFalse (test := syncTest i j)
        (p := .act (fun _ k => if k = i ∨ k = j then .pop else .keep))
        (s := fields i j base (digits (n+1) s) (digits 0 t)) (by simp [syncTest,fields,digits,Ne.symm hd]))
    | succ m =>
      have step := StackProg.Exec.act
        (fun (_ : K → Option Sym) k => if k = i ∨ k = j then StackAct.pop else .keep)
        (fields i j base (.one::digits n s) (.one::digits m t))
      rw [pop_both _ _ hd] at step
      have run := StackProg.Exec.loopTrue (test := syncTest i j)
        (by simp [syncTest,fields,Ne.symm hd]) step (ih m)
      simpa [sync,digits_succ,Nat.succ_sub_succ_eq_sub,Nat.succ_min_succ,
        Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using run

def atStops (i j : K) (h : K → Option Sym) : Bool :=
  decide (h i = some .stop ∧ h j = some .stop)

theorem test_after_sync (i j : K) (hd : i ≠ j) (base : K → List Sym) (n m : ℕ) (s t : List Sym) :
    atStops i j (fun k => (fields i j base (digits (n-m) s) (digits (m-n) t) k).head?) =
      decide (n = m) := by
  have stop (u : ℕ) (r : List Sym) : (digits u r).head? = some .stop ↔ u = 0 := by
    cases u <;> simp [digits,List.replicate_succ]
  simp [atStops,fields,Ne.symm hd,stop,Nat.sub_eq_zero_iff_le]
  rcases lt_trichotomy n m with h | rfl | h
  · simp [Nat.le_of_lt h, Nat.not_le_of_gt h, Nat.ne_of_lt h]
  · simp
  · simp [Nat.le_of_lt h, Nat.not_le_of_gt h, Nat.ne_of_gt h]

private def eat (i : K) : StackProg K Sym :=
  .act (fun _ k => if k = i then .pop else .keep)

private def skipDigits (i : K) : StackProg K Sym :=
  .loop (fun h => decide (h i = some .one)) (eat i)

def skip (i : K) : StackProg K Sym := .seq (skipDigits i) (eat i)

/-- The current fields are on separate stacks. This abstraction also allows
unrelated scratch stacks to hold arbitrary values. -/
private theorem eat_exec (i : K) (base : K → List Sym) (a : Sym) (t : List Sym) :
    (eat i).Exec (Function.update base i (a::t)) (Function.update base i t) 1 := by
  unfold eat
  have h := StackProg.Exec.act (fun (_ : K → Option Sym) k => if k = i then StackAct.pop else .keep)
    (Function.update base i (a::t))
  convert h using 1
  funext k
  by_cases hk : k = i <;> simp [StackProg.applyAct,StackAct.apply,hk,Function.update]

private theorem skipDigits_exec (i : K) (base : K → List Sym) (n : ℕ) (t : List Sym) :
    (skipDigits i).Exec (Function.update base i (digits n t))
      (Function.update base i (.stop :: t)) (3*n+1) := by
  induction n with
  | zero => apply StackProg.Exec.loopFalse; simp [digits]
  | succ n ih =>
    have h := StackProg.Exec.loopTrue (test := fun h : K → Option Sym => decide (h i = some .one))
      (by simp) (eat_exec i base .one (digits n t)) ih
    simpa [digits_succ,skipDigits,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

theorem skip_exec (i : K) (base : K → List Sym) (n : ℕ) (t : List Sym) :
    (skip i).Exec (Function.update base i (digits n t)) (Function.update base i t) (3*n+3) :=
  StackProg.Exec.seq (skipDigits_exec i base n t) (eat_exec i base .stop t)

private def flag (k : K) (a : Sym) : StackProg K Sym :=
  .act (fun _ j => if j = k then .push a else .keep)

private theorem flag_exec (k : K) (a : Sym) (base : K → List Sym) :
    (flag k a).Exec base (Function.update base k (a::base k)) 1 := by
  unfold flag
  have h := StackProg.Exec.act (fun (_ : K → Option Sym) j => if j = k then StackAct.push a else .keep) base
  convert h using 1
  funext j
  by_cases hj : j = k <;> simp [StackProg.applyAct,StackAct.apply,hj,Function.update]

def compareProg (i j out : K) : StackProg K Sym :=
  .seq (sync i j)
    (.seq (.branch (atStops i j) (flag out .one) (flag out .stop))
      (.seq (skip i) (skip j)))

/-- Compare two encoded numbers and consume both fields. The result is pushed
onto a third stack as a single symbol. The two input suffixes survive. -/
theorem compare_exec (i j out : K) (hij : i ≠ j) (hio : i ≠ out) (hjo : j ≠ out)
    (base : K → List Sym) (n m : ℕ) (s t : List Sym) :
    ∃ steps ≤ 3*(n+m)+12, (compareProg i j out).Exec
      (fields i j base (digits n s) (digits m t))
      (fields i j (Function.update base out ((if n = m then Sym.one else .stop)::base out)) s t) steps := by
  let initial := fields i j base (digits (n-m) s) (digits (m-n) t)
  let result := if n = m then Sym.one else .stop
  let changed := Function.update base out (result :: base out)
  let tests := StackProg.branch (atStops i j) (flag out .one) (flag out .stop)
  have htest := test_after_sync i j hij base n m s t
  have branchRun : tests.Exec initial (Function.update initial out (result::initial out)) 2 := by
    dsimp only [tests]
    by_cases h : n = m
    · rw [show result = Sym.one from if_pos h]
      exact StackProg.Exec.branchTrue (n := 1) (test := atStops i j) (q := flag out .stop) (s := initial) (htest.trans (decide_eq_true h)) (flag_exec out .one initial)
    · rw [show result = Sym.stop from if_neg h]
      exact StackProg.Exec.branchFalse (n := 1) (test := atStops i j) (p := flag out .one) (s := initial) (htest.trans (decide_eq_false h)) (flag_exec out .stop initial)
  have post : Function.update initial out (result::initial out) =
      fields i j changed (digits (n-m) s) (digits (m-n) t) := by
    funext k
    by_cases hi : k = i <;> by_cases hj : k = j <;> by_cases ho : k = out <;>
      simp_all [initial,fields,changed,Function.update]
  rw [post] at branchRun
  have clean₁ := skip_exec i (fields i j changed s (digits (m-n) t)) (n-m) s
  have clean₂ := skip_exec j (fields i j changed s t) (m-n) t
  have upd₁ (u v w : List Sym) : Function.update (fields i j changed v w) i u = fields i j changed u w := by
    funext k; by_cases h : k = i <;> simp [Function.update,fields,h]
  have upd₂ (u v w : List Sym) : Function.update (fields i j changed u v) j w = fields i j changed u w := by
    funext k; by_cases h : k = j <;> simp [Function.update,fields,h,Ne.symm hij]
  simp only [upd₁] at clean₁
  simp only [upd₂] at clean₂
  refine ⟨_,?_,StackProg.Exec.seq (sync_exec i j hij base n m s t)
    (StackProg.Exec.seq branchRun (StackProg.Exec.seq clean₁ clean₂))⟩
  omega

end VHC.UnaryCompare


namespace VHC.MemberScan
open CookPvsNP UnaryCompare
inductive Reg where | input | key | work | scratch | output
  deriving DecidableEq
instance : Fintype Reg where
  elems := {.input,.key,.work,.scratch,.output}
  complete := by intro x; cases x <;> simp
abbrev Key (X : Type) := Reg ⊕ X
private abbrev inp {X : Type} : Key X := .inl .input
private abbrev key {X : Type} : Key X := .inl .key
private abbrev work {X : Type} : Key X := .inl .work
private abbrev tmp {X : Type} : Key X := .inl .scratch
private abbrev out {X : Type} : Key X := .inl .output

def state {X : Type} (base : X → List Sym) (s q w r : List Sym) : Key X → List Sym
  | .inl .input => s
  | .inl .key => q
  | .inl .work => w
  | .inl .scratch => []
  | .inl .output => r
  | .inr k => base k

variable {X : Type} [DecidableEq X]

def body : StackProg (Key X) Sym :=
  .seq (popProg inp) (.seq (copyProg key work tmp) (compareProg inp work out))

def loop : StackProg (Key X) Sym :=
  .loop (fun h => decide (h inp = some .cons)) body

private theorem one (base : X → List Sym) (a n : ℕ) (s r : List Sym) :
    ∃ k ≤ 3*a + 9*n + 24,
      body.Exec (state base (.cons :: digits a s) (digits n []) [] r)
        (state base s (digits n []) [] ((if a = n then Sym.one else .stop)::r)) k := by
  let q := digits n []
  have pop := (stack_basic_macros inp (state base (.cons :: digits a s) q [] r)).2.1
  have h₁ : Function.update (state base (.cons :: digits a s) q [] r) inp (digits a s) =
        state base (digits a s) q [] r := by
    funext k; rcases k with k | k; · cases k <;> rfl
    rfl
  change (popProg inp).Exec _ (Function.update _ inp (digits a s)) 1 at pop
  rw [h₁] at pop
  have cp := stack_copy key work tmp (by simp [key,work]) (by simp [key,tmp]) (by simp [work,tmp])
    (state base (digits a s) q [] r) rfl
  have h₂ : Function.update (state base (digits a s) q [] r) work (q ++ []) =
        state base (digits a s) q q r := by
    rw [List.append_nil]
    funext k; rcases k with k | k; · cases k <;> rfl
    rfl
  change (copyProg key work tmp).Exec _ (Function.update _ work (q ++ [])) (6*q.length+3) at cp
  rw [h₂] at cp
  let base' := state base s q [] r
  obtain ⟨k,hk,hcmp⟩ := compare_exec (K := Key X) inp work out (by simp [inp,work])
    (by simp [inp,out]) (by simp [work,out]) base' a n s []
  have ea : fields inp work base' (digits a s) q = state base (digits a s) q q r := by
    funext z; rcases z with z | z; · cases z <;> rfl
    rfl
  let flag := if a = n then Sym.one else .stop
  have eb : fields inp work (Function.update base' out (flag::base' out)) s [] =
        state base s q [] (flag::r) := by
    funext z; rcases z with z | z; · cases z <;> rfl
    rfl
  rw [ea,eb] at hcmp
  refine ⟨_,?_,StackProg.Exec.seq pop (StackProg.Exec.seq cp hcmp)⟩
  simp [q,digits] at *
  omega

def bit (n a : ℕ) : Sym := if a = n then .one else .stop

/-- One flag per input vertex, in reverse order. The subprogram preserves
the comparison key and all stacks external to the scan. -/
theorem vertexTests (base : X → List Sym) (xs : List ℕ) (n : ℕ) (s r : List Sym) :
    ∃ k ≤ (9*n+28)*xs.length + 3*xs.sum + 1,
      loop.Exec (state base (Code.code xs ++ s) (digits n []) [] r)
        (state base (.nil::s) (digits n []) [] ((xs.map (bit n)).reverse ++ r)) k := by
  induction xs generalizing r with
  | nil =>
    refine ⟨1,by simp,?_⟩
    exact StackProg.Exec.loopFalse (by rfl)
  | cons a xs ih =>
    have ec : Code.code (a::xs) ++ s = Sym.cons :: digits a (Code.code xs ++ s) := by
      change ((a::xs).flatMap (fun x => Sym.cons :: Code.code x) ++ [Sym.nil]) ++ s = _
      simp only [List.flatMap_cons,List.cons_append,List.append_assoc]
      change _ = Sym.cons :: (List.replicate a Sym.one ++ Sym.stop :: _)
      simp only [show Code.code a = List.replicate a Sym.one ++ [.stop] from rfl,show Code.code xs = xs.flatMap (fun x => Sym.cons :: Code.code x) ++ [.nil] from rfl,List.append_assoc,List.singleton_append,List.nil_append]
    obtain ⟨j,hj,bodyRun⟩ := one base a n (Code.code xs ++ s) r
    obtain ⟨k,hk,tailRun⟩ := ih (bit n a :: r)
    have step := StackProg.Exec.loopTrue (test := fun h : Key X → Option Sym => decide (h inp = some .cons))
      (by rfl) bodyRun tailRun
    refine ⟨1+j+1+k,?_,?_⟩
    · simp only [List.length_cons,List.sum_cons,Nat.mul_add,Nat.mul_one]
      omega
    · rw [ec]
      simpa only [loop,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append] using step

theorem found_iff (xs : List ℕ) (n : ℕ) :
    Sym.one ∈ (xs.map (bit n)).reverse ↔ n ∈ xs := by
  simp [bit,List.mem_map]

/-- Discard failed comparisons until a successful flag or the end is reached. -/
def findMatch : StackProg (Key X) Sym :=
  .loop (fun h => decide (h out = some .stop)) (popProg out)

def membership : StackProg (Key X) Sym := .seq loop findMatch

theorem find_exec (base : X → List Sym) (s q r : List Sym) :
    ∃ t k, k ≤ 3*r.length+1 ∧
      findMatch.Exec (state base s q [] r) (state base s q [] t) k ∧
      t = r.dropWhile (· == Sym.stop) := by
  induction r with
  | nil => exact ⟨[],1,by simp,StackProg.Exec.loopFalse (by rfl),rfl⟩
  | cons a r ih =>
    by_cases h : a = .stop
    · subst a
      obtain ⟨t,k,hk,hr,ht⟩ := ih
      have hp := (stack_basic_macros out (state base s q [] (.stop::r))).2.1
      have e : Function.update (state base s q [] (.stop::r)) out r = state base s q [] r := by
        funext u; rcases u with u | u; · cases u <;> rfl
        rfl
      change (popProg out).Exec _ (Function.update _ out r) 1 at hp
      rw [e] at hp
      have run := StackProg.Exec.loopTrue (test := fun h : Key X → Option Sym => decide (h out = some .stop))
        (by rfl) hp hr
      exact ⟨t,_,by simp only [List.length_cons] <;> omega,run,by simpa using ht⟩
    · exact ⟨a::r,1,by omega,StackProg.Exec.loopFalse (by simpa [state,out] using h),by simp [h]⟩

theorem membership_bounded (base : X → List Sym) (xs : List ℕ) (n : ℕ) (s : List Sym) :
    ∃ t k, k ≤ (9*n+31)*xs.length+3*xs.sum+3 ∧
      membership.Exec (state base (Code.code xs ++ s) (digits n []) [] [])
        (state base (.nil::s) (digits n []) [] t) k ∧
      t.length ≤ xs.length ∧ (t.head? = some .one ↔ n ∈ xs) := by
  obtain ⟨j,hj,hr⟩ := vertexTests base xs n s []
  simp only [List.append_nil] at hr
  obtain ⟨t,k,hk,hs,ht⟩ := find_exec base (.nil::s) (digits n []) ((xs.map (bit n)).reverse)
  refine ⟨t,_,?_,StackProg.Exec.seq hr hs,?_,?_⟩
  · simp only [List.length_reverse,List.length_map] at hk
    rw [show 9*n+31 = (9*n+28)+3 by omega,Nat.add_mul]
    omega
  · have sub (l : List Sym) : (l.dropWhile (· == Sym.stop)).length ≤ l.length := by
      induction l with
      | nil => simp
      | cons a l ih => cases a <;> simp_all <;> omega
    rw [ht]
    simpa using sub ((xs.map (bit n)).reverse)
  · have detect (r : List Sym) (h : ∀ a ∈ r, a = .one ∨ a = .stop) :
        (r.dropWhile (· == Sym.stop)).head? = some .one ↔ Sym.one ∈ r := by
      induction r with
      | nil => simp
      | cons a r ih =>
        have hr' := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
        rcases h a (by simp) with rfl | rfl <;> simp [hr']
    rw [ht,detect,found_iff]
    intro a ha
    simp only [List.mem_reverse,List.mem_map] at ha
    obtain ⟨b,_,rfl⟩ := ha
    by_cases e : b = n <;> simp [bit,e]

theorem membership_exec (base : X → List Sym) (xs : List ℕ) (n : ℕ) (s : List Sym) :
    ∃ t k, k ≤ (9*n+31)*xs.length+3*xs.sum+3 ∧
      membership.Exec (state base (Code.code xs ++ s) (digits n []) [] [])
        (state base (.nil::s) (digits n []) [] t) k ∧
      (t.head? = some .one ↔ n ∈ xs) := by
  obtain ⟨t,k,hk,he,_,ht⟩ := membership_bounded base xs n s
  exact ⟨t,k,hk,he,ht⟩

end VHC.MemberScan


namespace VHC.MemberScan
open CookPvsNP UnaryCompare
variable {X : Type} [DecidableEq X]
private abbrev i : Key X := .inl .input
private abbrev q : Key X := .inl .key
private abbrev z : Key X := .inl .scratch
private abbrev o : Key X := .inl .output

def record (dst : X) : StackProg (Key X) Sym :=
  .act fun h j => if j = .inr dst then
    .push (if h o = some .one then .one else .stop) else .keep

def probe (vertices query dst : X) : StackProg (Key X) Sym :=
  .seq (copyProg (.inr vertices) i z) <| .seq (copyProg (.inr query) q z) <|
  .seq membership <| .seq (record dst) <| .seq (clearProg i) <| .seq (clearProg q) (clearProg o)

theorem probe_exec (vertices query dst : X) (base : X → List Sym)
    (xs : List ℕ) (n : ℕ) (hv : base vertices = Code.code xs) (hq : base query = Code.code n) :
    let bit := if n ∈ xs then Sym.one else Sym.stop
    ∃ k ≤ (9*n+40)*xs.length + 3*xs.sum + 6*(Code.code xs).length + 9*n + 32,
      (probe vertices query dst).Exec (state base [] [] [] [])
        (state (Function.update base dst (bit :: base dst)) [] [] [] []) k := by
  let s := state base [] [] [] []
  have a := stack_copy (.inr vertices) i z (by simp [i]) (by simp [z]) (by simp [i,z]) s (by rfl)
  have e₁ : Function.update s i (s (.inr vertices) ++ s i) = state base (Code.code xs) [] [] [] := by
    funext j; rcases j with j | j
    · cases j <;> simp [s,state,i,Function.update,hv]
    · rfl
  rw [e₁] at a
  let s' := state base (Code.code xs) [] [] []
  have b := stack_copy (.inr query) q z (by simp [q]) (by simp [z]) (by simp [q,z]) s' (by rfl)
  have e₂ : Function.update s' q (s' (.inr query) ++ s' q) = state base (Code.code xs) (digits n []) [] [] := by
    funext j; rcases j with j | j
    · cases j <;> simp [s',state,q,Function.update,hq] <;> rfl
    · rfl
  rw [e₂] at b
  obtain ⟨t,k,hk,hm,ht,hit⟩ := membership_bounded base xs n []
  simp only [List.append_nil] at hm
  let base' := Function.update base dst ((if n ∈ xs then Sym.one else .stop)::base dst)
  let mid := state base [.nil] (digits n []) [] t
  have recd : (record dst).Exec mid (state base' [.nil] (digits n []) [] t) 1 := by
    unfold record
    convert StackProg.Exec.act _ mid using 1
    funext j; rcases j with j | j
    · cases j <;> rfl
    · by_cases e : j = dst <;> simp_all [mid,base',state,o,StackProg.applyAct,StackAct.apply,Function.update]
  have ci := (stack_basic_macros i (state base' [.nil] (digits n []) [] t)).2.2
  have cq := (stack_basic_macros q (state base' [] (digits n []) [] t)).2.2
  have co := (stack_basic_macros o (state base' [] [] [] t)).2.2
  have ei : Function.update (state base' [.nil] (digits n []) [] t) i [] = state base' [] (digits n []) [] t := by
    funext j; rcases j with j | j; · cases j <;> rfl
    rfl
  have eq : Function.update (state base' [] (digits n []) [] t) q [] = state base' [] [] [] t := by
    funext j; rcases j with j | j; · cases j <;> rfl
    rfl
  have eo : Function.update (state base' [] [] [] t) o [] = state base' [] [] [] [] := by
    funext j; rcases j with j | j; · cases j <;> rfl
    rfl
  rw [ei] at ci
  rw [eq] at cq
  rw [eo] at co
  have run := StackProg.Exec.seq a (.seq b (.seq hm (.seq recd (.seq ci (.seq cq co)))))
  refine ⟨_,?_,run⟩
  change 6*(base vertices).length+3+1+(6*(base query).length+3+1+(k+1+(1+1+(3*1+1+1+(3*(digits n []).length+1+1+(3*t.length+1)))))) ≤ _
  rw [hv,hq,show Code.code n = digits n [] from rfl]
  simp only [digits,List.length_append,List.length_replicate,List.length_cons,List.length_nil,Nat.add_mul] at *
  omega

end VHC.MemberScan


namespace VHC.CutField
open CookPvsNP
variable {K : Type} [DecidableEq K]

def regs (i scratch o : K) (base : K → List Sym) (s t r : List Sym) (k : K) :=
  if k = i then s else if k = scratch then t else if k = o then r else base k

def move (i scratch : K) (h : K → Option Sym) (k : K) : StackAct Sym :=
  if k = i then .pop else if k = scratch then
    match h i with | some x => .push x | none => .keep
  else .keep

def before (i : K) (d : Sym) (h : K → Option Sym) := (h i).isSome && decide (h i ≠ some d)

def cut (i scratch o : K) (d : Sym) : StackProg K Sym :=
  .seq (.loop (before i d) (.act (move i scratch)))
    (.seq (.act (move i scratch)) (transferProg scratch (fun k => decide (k = o))))

private theorem move_exec (i j o : K) (hij : i ≠ j) (base : K → List Sym) (a : Sym) (s t r : List Sym) :
    (StackProg.act (move i j)).Exec (regs i j o base (a::s) t r) (regs i j o base s (a::t) r) 1 := by
  have h := StackProg.Exec.act (move i j) (regs i j o base (a::s) t r)
  convert h using 1
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all [StackProg.applyAct,regs,move,StackAct.apply]

private theorem loop_exec (i j o : K) (hij : i ≠ j) (base : K → List Sym) (d : Sym)
    (w : List Sym) (hd : d ∉ w) (s t r : List Sym) :
    (StackProg.loop (before i d) (.act (move i j))).Exec
      (regs i j o base (w ++ d :: s) t r) (regs i j o base (d::s) (w.reverse ++ t) r)
      (3*w.length+1) := by
  induction w generalizing t with
  | nil => simpa using (StackProg.Exec.loopFalse (test := before i d) (p := .act (move i j))
      (s := regs i j o base (d::s) t r) (by simp [before,regs]))
  | cons a w ih =>
    have ha : a ≠ d := by intro e; subst a; simp at hd
    have hw := ih (fun hm => hd (List.mem_cons_of_mem _ hm)) (a::t)
    have h := StackProg.Exec.loopTrue (test := before i d)
      (by simp [before,regs,ha]) (move_exec i j o hij base a (w ++ d::s) t r) hw
    simpa [List.append_assoc,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

/-- Detach the first delimiter-terminated field, including its delimiter, and
prefix it in forward order to the output stack. The scratch stack is cleared. -/
theorem cut_exec (i j o : K) (hij : i ≠ j) (hio : i ≠ o) (hjo : j ≠ o)
    (base : K → List Sym) (d : Sym) (w : List Sym) (hd : d ∉ w) (s r : List Sym) :
    (cut i j o d).Exec (regs i j o base (w ++ d::s) [] r)
      (regs i j o base s [] (w ++ d::r)) (6*w.length+8) := by
  have h := loop_exec i j o hij base d w hd s [] r
  simp only [List.append_nil] at h
  have p := move_exec i j o hij base d s w.reverse r
  let src := regs i j o base s (d::w.reverse) r
  have tr := stack_transfer j (fun k => decide (k=o)) src
  have res : transferStore j (fun k => decide (k=o)) src = regs i j o base s [] (w ++ d::r) := by
    funext k
    by_cases hi : k = i <;> by_cases hj : k = j <;> by_cases ho : k = o <;>
      simp_all [transferStore,regs,src,Ne.symm hij,List.append_assoc]
  rw [res] at tr
  have len : (src j).length = w.length+1 := by simp [src,regs,Ne.symm hij]
  rw [len] at tr
  have run := StackProg.Exec.seq h (StackProg.Exec.seq p tr)
  rw [show 6*w.length+8 = 3*w.length+1+1+(1+1+(3*(w.length+1)+1)) by omega]
  exact run

/-- Framed specification for composing extractions in an arbitrary store. -/
theorem cut_at (i j o : K) (hij : i ≠ j) (hio : i ≠ o) (hjo : j ≠ o)
    (st : K → List Sym) (d : Sym) (w : List Sym) (hd : d ∉ w) (s : List Sym)
    (hi : st i = w ++ d :: s) (hj : st j = []) :
    (cut i j o d).Exec st
      (Function.update (Function.update st i s) o (w ++ d :: st o)) (6*w.length+8) := by
  have h := cut_exec i j o hij hio hjo st d w hd s (st o)
  have e : regs i j o st (w ++ d :: s) [] (st o) = st := by
    funext k
    by_cases a : k = i <;> by_cases b : k = j <;> by_cases c : k = o <;> simp_all [regs]
  rw [e] at h
  convert h using 1
  funext k
  by_cases a : k = i <;> by_cases b : k = j <;> by_cases c : k = o <;>
    simp_all [regs,Function.update]

private theorem loop_missing (i j o : K) (hij : i ≠ j) (base : K → List Sym) (d : Sym)
    (w : List Sym) (hd : d ∉ w) (t r : List Sym) :
    (StackProg.loop (before i d) (.act (move i j))).Exec
      (regs i j o base w t r) (regs i j o base [] (w.reverse ++ t) r)
      (3*w.length+1) := by
  induction w generalizing t with
  | nil => simpa using (StackProg.Exec.loopFalse (test := before i d) (p := .act (move i j))
      (s := regs i j o base [] t r) (by simp [before,regs]))
  | cons a w ih =>
    have ha : a ≠ d := by intro e; subst a; simp at hd
    have hw := ih (fun hm => hd (List.mem_cons_of_mem _ hm)) (a::t)
    have h := StackProg.Exec.loopTrue (test := before i d)
      (by simp [before,regs,ha]) (move_exec i j o hij base a w t r) hw
    simpa [List.append_assoc,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h


/-- Without a delimiter the field extractor drains the whole input, with the
same linear bound. This covers malformed words in the Cook clock. -/
theorem missing_at (i j o : K) (hij : i ≠ j) (hio : i ≠ o) (hjo : j ≠ o)
    (st : K → List Sym) (d : Sym) (hd : d ∉ st i) (hj : st j = []) :
    (cut i j o d).Exec st (Function.update (Function.update st i []) o (st i ++ st o))
      (6*(st i).length+5) := by
  let w := st i
  let r := st o
  have scan := loop_missing i j o hij st d w hd [] r
  simp only [List.append_nil] at scan
  let mid := regs i j o st [] w.reverse r
  have nop : (StackProg.act (move i j)).Exec mid mid 1 := by
    convert StackProg.Exec.act (move i j) mid using 1
    funext k
    by_cases hi : k = i <;> by_cases h : k = j <;>
      simp_all [mid,regs,StackProg.applyAct,move,StackAct.apply]
  have tr := stack_transfer j (fun k => decide (k=o)) mid
  have len : (mid j).length = w.length := by simp [mid,regs,Ne.symm hij]
  rw [len] at tr
  have run := StackProg.Exec.seq scan (StackProg.Exec.seq nop tr)
  have init : regs i j o st w [] r = st := by
    funext k
    by_cases a : k = i <;> by_cases b : k = j <;> by_cases c : k = o <;> simp_all [regs,w,r]
  have fin : transferStore j (fun k => decide (k=o)) mid =
      Function.update (Function.update st i []) o (w ++ st o) := by
    funext k
    by_cases a : k = i <;> by_cases b : k = j <;> by_cases c : k = o <;>
      simp_all [transferStore,mid,regs,w,r,Function.update,Ne.symm hij]
  rw [init,fin] at run
  change (cut i j o d).Exec _ _ (6*w.length+5)
  rw [show 6*w.length+5 = 3*w.length+1+1+(1+1+(3*w.length+1)) by omega]
  exact run

end VHC.CutField


namespace VHC.YoungControl.VertexMask
open CookPvsNP

inductive Cell where | stream | row | query | bits | tmp
  deriving DecidableEq
instance : Fintype Cell where
  elems := {.stream,.row,.query,.bits,.tmp}
  complete := by intro j; cases j <;> simp
open Cell
abbrev Key := MemberScan.Key Cell
def base (w x : List Sym) (u : ℕ) (flags : List Sym) : Cell → List Sym
  | .stream => w | .row => x | .query => Code.code u | .bits => flags | .tmp => []
def st (w x : List Sym) (u : ℕ) (flags : List Sym) :=
  MemberScan.state (base w x u flags) [] [] [] []

private def body : StackProg Key Sym :=
  .seq (popProg (.inr stream)) <| .seq (CutField.cut (.inr stream) (.inr tmp) (.inr row) .nil) <|
  .seq (MemberScan.probe row query bits) (clearProg (.inr row))

def bit (u : ℕ) (x : List ℕ) := if u ∈ x then Sym.one else .stop

private def cost (u : ℕ) (x : List ℕ) :=
  (9*u+40)*x.length + 3*x.sum + 15*(Code.code x).length + 9*u + 46

private theorem one (u : ℕ) (x : List ℕ) (tail flags : List Sym) :
    ∃ t ≤ cost u x, body.Exec (st (.cons :: (Code.code x ++ tail)) [] u flags)
      (st tail [] u (bit u x :: flags)) t := by
  let z := st (.cons :: (Code.code x ++ tail)) [] u flags
  let mid := st (Code.code x ++ tail) [] u flags
  let ready := st tail (Code.code x) u flags
  have pop : (popProg (.inr stream)).Exec z mid 1 := by
    convert (stack_basic_macros (Sum.inr stream : Key) z).2.1 using 1
    funext j; rcases j with j|j <;> cases j <;> rfl
  let pre := x.flatMap (fun a => Sym.cons :: Code.code a)
  have nilfree : Sym.nil ∉ pre := by simp [pre,Code.code]
  have cx : Code.code x = pre ++ [.nil] := rfl
  have cut := CutField.cut_at (Sum.inr stream : Key) (.inr tmp) (.inr row) (by decide) (by decide)
    (by decide) mid .nil pre nilfree tail (by change Code.code x ++ tail = _; simp [cx,List.append_assoc]) rfl
  have ec : Function.update (Function.update mid (.inr stream) tail) (.inr row) (pre ++ .nil :: mid (.inr row)) = ready := by
    funext j; rcases j with j|j <;> cases j <;> rfl
  rw [ec] at cut
  let fl := bit u x :: flags
  obtain ⟨k,hk,probe⟩ := MemberScan.probe_exec row query bits (base tail (Code.code x) u flags) x u rfl rfl
  have recd : Function.update (base tail (Code.code x) u flags) bits fl = base tail (Code.code x) u fl := by
    funext j; cases j <;> rfl
  change (MemberScan.probe row query bits).Exec ready
    (MemberScan.state (Function.update (base tail (Code.code x) u flags) bits fl) [] [] [] []) k at probe
  rw [recd] at probe
  let finalSt := st tail (Code.code x) u fl
  have cl := (stack_basic_macros (Sum.inr row : Key) finalSt).2.2
  have eq : Function.update finalSt (.inr row) [] = st tail [] u fl := by
    funext j; rcases j with j|j <;> cases j <;> rfl
  rw [eq] at cl
  have result := StackProg.Exec.seq pop (.seq cut (.seq probe cl))
  refine ⟨_,?_,result⟩
  have len : (Code.code x).length = pre.length+1 := by rw [cx]; simp
  change 1+1+(6*pre.length+8+1+(k+1+(3*(Code.code x).length+1))) ≤ cost u x
  unfold cost <;> omega

private def more (h : Key → Option Sym) := decide (h (.inr stream) = some .cons)
def scan : StackProg Key Sym := .loop more body

theorem scan_run (tests : List (List ℕ)) (u : ℕ) (flags : List Sym) :
    ∃ t ≤ (tests.map (fun x => cost u x + 2)).sum+1,
      scan.Exec (st (Code.code tests) [] u flags)
        (st [.nil] [] u ((tests.map (bit u)).reverse ++ flags)) t := by
  induction tests generalizing flags with
  | nil => exact ⟨1,by simp,.loopFalse (by rfl)⟩
  | cons x xs ih =>
    obtain ⟨k,hk,p⟩ := one u x (Code.code xs) flags
    obtain ⟨m,hm,q⟩ := ih (bit u x :: flags)
    have r := StackProg.Exec.loopTrue (test := more)
      (show more (fun j => (st (.cons::(Code.code x ++ Code.code xs)) [] u flags j).head?) = true from rfl) p q
    refine ⟨1+k+1+m,?_,?_⟩
    · simp only [List.map_cons,List.sum_cons] <;> omega
    · have e : Code.code (x::xs) = Sym.cons :: (Code.code x ++ Code.code xs) := by simp [Code.code,List.append_assoc]
      rw [e]; simpa [scan,List.reverse_cons,List.append_assoc] using r

theorem scan_clock (tests : List (List ℕ)) (u : ℕ) :
    (tests.map (fun x => cost u x + 2)).sum+1 ≤ (9*u+110)*(Code.code tests).length := by
  have len (x : List ℕ) : (Code.code x).length = x.sum+2*x.length+1 := by
    induction x with
    | nil => rfl
    | cons a xs ih =>
      have e : Code.code (a::xs) = Sym.cons :: (Code.code a ++ Code.code xs) := by simp [Code.code,List.append_assoc]
      rw [e]; simp only [List.length_cons,List.length_append,List.sum_cons,ih]
      have := show (Code.code a).length=a+1 by simp [Code.code]
      omega
  induction tests with
  | nil => change 1 ≤ (9*u+110)*1 <;> omega
  | cons x xs ih =>
    have e : Code.code (x::xs) = Sym.cons :: (Code.code x ++ Code.code xs) := by simp [Code.code,List.append_assoc]
    rw [e]; simp only [List.length_cons,List.length_append,List.map_cons,List.sum_cons]
    have h := Nat.mul_le_mul_left (9*u+40) (show x.length ≤ (Code.code x).length by rw [len] <;> omega)
    have sx := len x
    unfold cost at ih ⊢
    rw [show 9*u+110=(9*u+40)+70 by omega,Nat.mul_add,Nat.mul_add]
    simp only [Nat.add_mul,Nat.mul_one] at *
    omega

end VHC.YoungControl.VertexMask


namespace VHC.YoungControl.TestGroups
open CookPvsNP
open RotatedInterval (payload)

inductive Cell where | mask | idx | scratch | hits | misses
  deriving DecidableEq
open Cell
instance : Fintype Cell where
  elems := {mask,idx,scratch,hits,misses}
  complete := by intro j; cases j <;> simp

def mark (b : Bool) : Sym := if b then .one else .stop
def flags (f : ℕ → Bool) (n : ℕ) := (List.range n).reverse.map (mark ∘ f)
def group (f : ℕ → Bool) (n : ℕ) := ((List.range n).filter f).map (5 + ·)

def store (m : List Sym) (i : ℕ) (yes no : List Sym) : Cell → List Sym
  | .mask => m | .idx => Code.code i | .scratch => [] | .hits => yes | .misses => no

private def dropAct (_ : Cell → Option Sym) (j : Cell) : StackAct Sym :=
  if j=mask ∨ j=idx then .pop else .keep
private def emit (r : Cell) : StackProg Cell Sym :=
  .seq (.act dropAct) (.seq (copyProg idx r scratch) (pushProg r .cons))
private def yesTest (h : Cell → Option Sym) := decide (h mask = some .one)
private def more (h : Cell → Option Sym) := (h mask).isSome
private def body : StackProg Cell Sym := .branch yesTest (emit hits) (emit misses)
def classifier : StackProg Cell Sym := .loop more body

private theorem step_run (b : Bool) (i : ℕ) (m yes no : List Sym) :
    let w := Sym.cons :: Code.code i
    body.Exec (store (mark b :: m) (i+1) yes no)
      (store m i (if b then w++yes else yes) (if b then no else w++no)) (6*i+14) := by
  intro w
  let src := store (mark b :: m) (i+1) yes no
  let mid := store m i yes no
  have drop : (StackProg.act dropAct).Exec src mid 1 := by
    convert StackProg.Exec.act _ src using 1
    funext j; cases j <;> rfl
  let r := if b then hits else misses
  let copied := Function.update mid r (mid idx ++ mid r)
  have cp := stack_copy idx r scratch (by cases b <;> decide) (by decide) (by cases b <;> decide) mid rfl
  have push := (stack_basic_macros r copied).1 Sym.cons
  have e : Function.update copied r (.cons :: copied r) =
      store m i (if b then w++yes else yes) (if b then no else w++no) := by
    funext j; cases b <;> cases j <;> rfl
  rw [e] at push
  have len : (mid idx).length=i+1 := by simp [mid,store,Code.code]
  rw [len] at cp
  have run := StackProg.Exec.seq drop (.seq cp push)
  rw [show 6*i+14=1+(1+1+(6*(i+1)+3+1+1)) by omega]
  cases b
  · exact .branchFalse (by rfl) run
  · exact .branchTrue (by rfl) run

/-- A reverse scan partitions the graph-test candidate identifiers into their
two ordered subsequences. Both stacks may already contain an arbitrary suffix. -/
theorem classify (f : ℕ → Bool) (n : ℕ) (yes no : List Sym) :
    ∃ t ≤ (6*(5+n)+16)*n+1, classifier.Exec (store (flags f n) (5+n) yes no)
      (store [] 5 (payload (group f n) ++ yes) (payload (group (fun i => !(f i)) n) ++ no)) t := by
  induction n generalizing yes no with
  | zero => exact ⟨1,by simp,.loopFalse (by rfl)⟩
  | succ n ih =>
    let w := Sym.cons :: Code.code (5+n)
    obtain ⟨t,ht,r⟩ := ih (if f n then w++yes else yes) (if f n then no else w++no)
    have p := step_run (f n) (5+n) (flags f n) yes no
    have run := StackProg.Exec.loopTrue (test := more) (by rfl) p r
    refine ⟨1+(6*(5+n)+14)+1+t,?_,?_⟩
    · have h := Nat.mul_le_mul_right n (show 6*(5+n)+16 ≤ 6*(5+(n+1))+16 by omega)
      rw [Nat.mul_succ] <;> omega
    · cases h : f n <;> simpa [classifier,group,flags,List.range_succ,List.reverse_append,
        mark,Function.comp_def,h,payload,w,List.append_assoc,Nat.add_assoc] using run

def hit (tests : List (List ℕ)) (u i : ℕ) := (tests.getD i []).contains u

theorem flags_eq (tests : List (List ℕ)) (u : ℕ) :
    flags (hit tests u) tests.length = (tests.map (VertexMask.bit u)).reverse := by
  unfold flags
  rw [List.map_reverse]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi hj
  have h : i < tests.length := by simpa using hj
  simp only [List.getElem_map,List.getElem_range,Function.comp_apply,hit,
    List.getD_eq_getElem?_getD,getElem?_pos tests i h,Option.getD_some]
  simp [mark,VertexMask.bit]

theorem vertex_order (tests : List (List ℕ)) (bad : Bool) (u : ℕ) :
    vertexBallot tests bad u = [2] ++ group (hit tests u) tests.length ++
      (if bad then [1,4,0] else [1,0,4]) ++ group (fun i => !(hit tests u i)) tests.length ++ [3] := rfl

end VHC.YoungControl.TestGroups


namespace VHC.CookScan
open CookPvsNP
variable {A Q : Type} [Fintype Q] (D : DFA A Q)

noncomputable abbrev machine : TM A := by
  classical
  exact {
    Q := Q ⊕ Bool
    q₀ := Sum.inl D.start
    qaccept := Sum.inr true
    qreject := Sum.inr false
    accept_ne_reject := by simp
    δ := fun q a => match q, a with
      | .inl p, some x => (.inl (D.step p x), some x, .right)
      | .inl p, none => (.inr (decide (p ∈ D.accept)), none, .right)
      | .inr b, t => (.inr b, t, .right)
  }

def cfg (q : Q) (left : List (Option A)) (xs : List A) :
    Cfg A (Q ⊕ Bool) :=
  ⟨.inl q, left, (xs.map some).headD none, (xs.map some).tail⟩

open Classical in
theorem scan (q : Q) (l : List (Option A)) (xs : List A) :
    ((machine D).run (xs.length + 1) (cfg q l xs)).state =
      Sum.inr (decide (D.evalFrom q xs ∈ D.accept)) := by
  classical
  induction xs generalizing q l with
  | nil => by_cases h : q ∈ D.accept <;> simp [cfg, TM.run, TM.step, TM.IsHalting, machine,h]
  | cons x xs ih =>
    unfold TM.run
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : (machine D).step (cfg q l (x :: xs)) = cfg (D.step q x) (some x :: l) xs := by
      simp [TM.step, TM.IsHalting, cfg, machine]
    rw [e]
    exact ih (D.step q x) (some x :: l)

theorem stable {Γ : Type} (M : TM Γ) (c : Cfg Γ M.Q) (h : M.IsHalting c) (n : ℕ) :
    M.run n c = c := by
  apply Function.iterate_fixed
  simp [TM.step, h]

theorem acceptsAt {Γ : Type} (M : TM Γ) (x : List Γ) (t : ℕ) (h : M.HaltsWithin t x) :
    M.Accepts x ↔ (M.run t (M.init x)).state = M.qaccept := by
  refine ⟨?_, fun e => ⟨t,e⟩⟩
  rintro ⟨n,hn⟩
  rcases le_total n t with hnt | htn
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hnt
    rw [Nat.add_comm, TM.run, Function.iterate_add_apply]
    exact (congrArg Cfg.state (stable M _ (Or.inl hn) d)).trans hn
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le htn
    rw [Nat.add_comm, TM.run, Function.iterate_add_apply] at hn
    exact (congrArg Cfg.state (stable M _ h d)).symm.trans hn

theorem dfa_in_P [Fintype A] : (D.accepts : Lang A) ∈ P A := by
  classical
  refine ⟨A, inferInstance, Function.Embedding.refl A, machine D, 1, ?_, ?_⟩
  · intro w
    simp only [pow_one, Function.Embedding.coe_refl, List.map_id_fun]
    have hs := scan D D.start [] w
    change (machine D).IsHalting ((machine D).run (w.length + 1) (cfg D.start [] w))
    unfold TM.IsHalting
    rw [hs]
    by_cases h : D.evalFrom D.start w ∈ D.accept <;> simp [h, machine]
  · intro w
    simp only [Function.Embedding.coe_refl, List.map_id_fun]
    have hs := scan D D.start [] w
    change ((machine D).run (w.length + 1) ((machine D).init w)).state = _ at hs
    have hh : (machine D).HaltsWithin (w.length + 1) w := by
      unfold TM.HaltsWithin TM.IsHalting
      rw [hs]
      by_cases h : D.evalFrom D.start w ∈ D.accept <;> simp [h, machine]
    change D.evalFrom D.start w ∈ D.accept ↔ (machine D).Accepts w
    rw [acceptsAt _ _ _ hh, hs]
    change _ ↔ Sum.inr (α := Q) _ = .inr true
    simp

end VHC.CookScan


namespace VHC.CodeScan
open CookPvsNP
abbrev L := Lang Sym
def pref {α : Type} [Code α] (K : L) : L :=
  {s | ∃ (a : α) (t : List Sym), t ∈ K ∧ s = Code.code a ++ t}

-- A step either rejects, finishes the current field, or requests its next symbol.
abbrev Next (Q : Type) := Option (Option Q)
def rest {Q : Type} (D : Q → L → L) (r : Next Q) (K : L) : L :=
  match r with
  | none => ∅
  | some none => K
  | some (some q) => D q K

structure Reader (α : Type) [Code α] where
  Q : Type
  [fin : Fintype Q]
  start : Q
  step : Q → Sym → Next Q
  den : Q → L → L
  initial : ∀ K, den start K = pref (α := α) K
  empty : ∀ q K, [] ∉ den q K
  deriv : ∀ q a K s, a :: s ∈ den q K ↔ s ∈ rest den (step q a) K

attribute [instance] Reader.fin

private theorem nz : Code.code (0 : ℕ) = [Sym.stop] := rfl
private theorem ns (n : ℕ) : Code.code (n+1) = Sym.one :: Code.code n := by
  change List.replicate (n+1) Sym.one ++ [Sym.stop] = _
  rw [List.replicate_succ]; rfl

def natural : Reader ℕ where
  Q := Unit
  start := ()
  step _ a := match a with
    | .one => some (some ())
    | .stop => some none
    | _ => none
  den _ K := pref (α := ℕ) K
  initial _ := rfl
  empty _ K := by rintro ⟨n,t,_,h⟩; cases n <;> simp [nz,ns] at h
  deriv _ a K s := by
    constructor
    · rintro ⟨n,t,ht,h⟩
      cases n with
      | zero => simp [nz] at h; obtain ⟨rfl,rfl⟩ := h; exact ht
      | succ n => simp [ns] at h; obtain ⟨rfl,rfl⟩ := h; exact ⟨n,t,ht,rfl⟩
    · cases a with
      | one => rintro ⟨n,t,ht,rfl⟩; exact ⟨n+1,t,ht,by simp [ns]⟩
      | stop => intro h; exact ⟨0,s,h,rfl⟩
      | cons | nil => exact False.elim

private def route {Q R : Type} (f : Q → R) (done_ : Next R) : Next Q → Next R
  | none => none
  | some none => done_
  | some (some q) => some (some (f q))

def pair {α β : Type} [Code α] [Code β] (p : Reader α) (r : Reader β) : Reader (α × β) where
  Q := p.Q ⊕ r.Q
  start := .inl p.start
  step q a := match q with
    | .inl i => route Sum.inl (some (some (.inr r.start))) (p.step i a)
    | .inr j => route Sum.inr (some none) (r.step j a)
  den q K := match q with
    | .inl i => p.den i (r.den r.start K)
    | .inr j => r.den j K
  initial K := by
    change p.den p.start (r.den r.start K) = _
    rw [p.initial,r.initial]
    ext s
    constructor
    · rintro ⟨a,_,⟨b,t,ht,rfl⟩,rfl⟩
      exact ⟨(a,b),t,ht,(List.append_assoc ..).symm⟩
    · rintro ⟨⟨a,b⟩,t,ht,rfl⟩
      exact ⟨a,_,⟨b,t,ht,rfl⟩,List.append_assoc ..⟩
  empty q K := by cases q with | inl i => exact p.empty _ _ | inr j => exact r.empty _ _
  deriv q a K s := by
    cases q with
    | inl i =>
      refine (p.deriv i a _ _).trans ?_
      rcases e : p.step i a with _ | (_ | j) <;> simp [e,route,rest]
    | inr i =>
      refine (r.deriv i a _ _).trans ?_
      rcases e : r.step i a with _ | (_ | j) <;> simp [e,route,rest]

private theorem ln {α : Type} [Code α] : Code.code ([] : List α) = [Sym.nil] := rfl
private theorem lc {α : Type} [Code α] (x : α) (xs : List α) :
    Code.code (x::xs) = Sym.cons :: (Code.code x ++ Code.code xs) := by
  change ((x::xs).flatMap _ ++ [Sym.nil]) = _
  simp [List.append_assoc]; rfl

def list {α : Type} [Code α] (p : Reader α) : Reader (List α) where
  Q := Option p.Q
  start := none
  step q a := match q with
    | some i => route some (some (some none)) (p.step i a)
    | none => match a with
      | .nil => some none
      | .cons => some (some (some p.start))
      | _ => none
  den q K := match q with
    | none => pref (α := List α) K
    | some i => p.den i (pref (α := List α) K)
  initial _ := rfl
  empty q K := by
    cases q with
    | some i => exact p.empty _ _
    | none => rintro ⟨xs,t,ht,h⟩; cases xs <;> simp [ln,lc] at h
  deriv q a K s := by
    cases q with
    | some i =>
      refine (p.deriv i a _ _).trans ?_
      rcases e : p.step i a with _ | (_ | j) <;> simp [e,route,rest]
    | none =>
      constructor
      · rintro ⟨xs,t,ht,h⟩
        cases xs with
        | nil => simp [ln] at h; obtain ⟨rfl,rfl⟩ := h; exact ht
        | cons x xs =>
          simp [lc,List.append_assoc] at h
          obtain ⟨rfl,rfl⟩ := h
          change _ ∈ p.den p.start _
          rw [p.initial]
          exact ⟨x,_,⟨xs,t,ht,rfl⟩,rfl⟩
      · cases a with
        | nil => intro h; exact ⟨[],s,h,rfl⟩
        | cons =>
          change s ∈ p.den p.start _ → _
          rw [p.initial]
          rintro ⟨x,_,⟨xs,t,ht,rfl⟩,rfl⟩
          exact ⟨x::xs,t,ht,by simp [lc,List.append_assoc]⟩
        | one | stop => exact False.elim

def dfa {α : Type} [Code α] (p : Reader α) : DFA Sym (Next p.Q) where
  start := some (some p.start)
  step q a := match q with
    | some (some i) => p.step i a
    | _ => none
  accept := {some none}

theorem dfa_codes {α : Type} [Code α] (p : Reader α) :
    Set.range (Code.code (α := α)) = ((dfa p).accepts : Lang Sym) := by
  let D := dfa p
  have spec (s : List Sym) (q : Next p.Q) :
      D.evalFrom q s ∈ D.accept ↔ s ∈ rest p.den q {[]} := by
    induction s generalizing q with
    | nil =>
      rcases q with _ | (_ | i) <;> simp [D,dfa,rest,p.empty]
    | cons a s ih =>
      rw [DFA.evalFrom_cons,ih]
      rcases q with _ | (_ | i)
      · simp [D,dfa,rest]
      · simp [D,dfa,rest]
      · exact (p.deriv i a _ _).symm
  have eqn : Set.range (Code.code (α := α)) = (D.accepts : Lang Sym) := by
    ext s
    change (∃ x, Code.code x = s) ↔ D.evalFrom (some (some p.start)) s ∈ D.accept
    rw [spec]
    change _ ↔ s ∈ p.den p.start _
    rw [p.initial]
    simp [pref,eq_comm]
  exact eqn

theorem codes_in_P {α : Type} [Code α] (p : Reader α) :
    Set.range (Code.code (α := α)) ∈ P Sym := by
  rw [dfa_codes p]
  exact CookScan.dfa_in_P _

/-- Type-directed compilation for the schemas used by the election reductions. -/
class HasReader (α : Type) [Code α] where
  reader : Reader α

instance : HasReader ℕ := ⟨natural⟩
instance {α β : Type} [Code α] [Code β] [HasReader α] [HasReader β] : HasReader (α × β) :=
  ⟨pair HasReader.reader HasReader.reader⟩
instance {α : Type} [Code α] [HasReader α] : HasReader (List α) := ⟨list HasReader.reader⟩

theorem validCodes {α : Type} [Code α] [HasReader α] :
    Set.range (Code.code (α := α)) ∈ P Sym := codes_in_P HasReader.reader

theorem memberAddCodes :
    Set.range (Code.code (α := List ℕ × List ℕ × List (ℕ × ℕ) × ℕ × ℕ)) ∈ P Sym :=
  validCodes

end VHC.CodeScan


namespace VHC.StackGuard
open CookPvsNP
variable {K Q : Type} [DecidableEq K] [DecidableEq Q]

abbrev Bank (Q : Type) := Option Q
abbrev Key (Q K : Type) := Bank Q ⊕ K
private abbrev rev : Key Q K := .inl none
private abbrev mark (q : Q) : Key Q K := .inl (some q)

private def bank (q : Q) (r : List Sym) : Bank Q → List Sym
  | none => r
  | some j => if j = q then [.one] else []

private def config (i : K) (q : Q) (r s : List Sym) : Key Q K → List Sym :=
  Sum.elim (bank q r) (fun j => if j = i then s else [])

private noncomputable def advance (D : DFA Sym Q) (i : K) (h : Key Q K → Option Sym) :
    Key Q K → StackAct Sym := by
  classical
  exact fun j => match j with
    | .inr x => if x = i then .pop else .keep
    | .inl none => match h (.inr i) with | some a => .push a | none => .keep
    | .inl (some t) =>
      if ∃ q a, h (mark q) = some .one ∧ h (.inr i) = some a ∧ D.step q a = t then
        if (h (mark t)).isSome then .keep else .push .one
      else .pop

private theorem advance_exec (D : DFA Sym Q) (i : K) (q : Q) (a : Sym) (s r : List Sym) :
    (StackProg.act (advance D i)).Exec (config i q r (a::s)) (config i (D.step q a) (a::r) s) 1 := by
  classical
  convert StackProg.Exec.act (advance D i) (config i q r (a::s)) using 1
  funext j
  rcases j with (_ | t) | x
  · simp [StackProg.applyAct,advance,config,bank,StackAct.apply]
  · have transition : (∃ q' a', ((config i q r (a::s)) (mark q')).head? = some .one ∧
        ((config i q r (a::s)) (.inr i)).head? = some a' ∧ D.step q' a' = t) ↔ D.step q a = t := by
      simp [config,bank,mark,apply_ite]
    simp only [StackProg.applyAct,advance,transition]
    by_cases new : D.step q a = t
    · rw [if_pos new]
      subst t
      by_cases old : D.step q a = q <;> simp [config,bank,mark,StackAct.apply,old]
    · rw [if_neg new]
      by_cases old : t = q <;> simp only [config,bank,Sum.elim_inl,if_neg (Ne.symm new),StackAct.apply] <;> simp [old]
  · by_cases h : x = i <;> simp [StackProg.applyAct,config,advance,h,StackAct.apply]

private noncomputable def scan (D : DFA Sym Q) (i : K) : StackProg (Key Q K) Sym :=
  .loop (fun h => (h (.inr i)).isSome) (.act (advance D i))

private theorem scan_exec (D : DFA Sym Q) (i : K) (s : List Sym) (q : Q) (r : List Sym) :
    (scan D i).Exec (config i q r s) (config i (D.evalFrom q s) (s.reverse ++ r) []) (3*s.length+1) := by
  induction s generalizing q r with
  | nil =>
    simpa [scan] using (StackProg.Exec.loopFalse (p := .act (advance D i))
      (test := fun h => (h (.inr i)).isSome) (s := config i q r []) (by simp [config]))
  | cons a s ih =>
    have h := StackProg.Exec.loopTrue (test := fun h : Key Q K → Option Sym => (h (.inr i)).isSome)
      (by simp [config]) (advance_exec D i q a s r) (ih (D.step q a) (a::r))
    simpa [scan,DFA.evalFrom_cons,List.append_assoc,Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h



private noncomputable def accepts (D : DFA Sym Q) (h : Key Q K → Option Sym) : Bool := by
  classical
  exact decide (∃ q ∈ D.accept, h (mark q) = some .one)

private noncomputable def wrapper (D : DFA Sym Q) (i : K) (p : StackProg K Sym) :
    StackProg (Key Q K) Sym :=
  .seq (pushProg (mark D.start) .one) <| .seq (scan D i) <|
    .seq (transferProg rev (fun j => decide (j = .inr i))) <|
    .branch (accepts D) (StackFrame.right p) (.act (fun _ _ => .keep))

private def start (i : K) (w : List Sym) (j : K) := if j = i then w else []

/-- A polynomial source clock is required only on the DFA language.
The compiled Cook machine halts on all strings and returns the empty word
outside that language. -/
theorem guarded_polytime [Fintype K] [Fintype Q] (D : DFA Sym Q) (i o : K) (hio : o ≠ i)
    (p : StackProg K Sym) (f : List Sym → List Sym) (C d : ℕ)
    (spec : ∀ w ∈ D.accepts, ∃ t n, p.Exec (start i w) t n ∧ t o = f w ∧
      n ≤ C*(w.length+1)^d) :
    ∃ g : List Sym → List Sym, PolyTimeComputable g ∧
      (∀ w ∈ D.accepts, g w = f w) ∧ (∀ w ∉ D.accepts, g w = []) := by
  classical
  let g := fun w => if w ∈ D.accepts then f w else []
  refine ⟨g,?_,fun w hw => if_pos hw,fun w hw => if_neg hw⟩
  obtain ⟨e,he⟩ := polynomial_absorb (C+6) (d+1) 10
  apply stack_program_polytime (wrapper D i p) (.inr i) (.inr o) g e
  intro w
  let init := fun j : Key Q K => if j = .inr i then w else []
  let q := D.evalFrom D.start w
  let bank' := bank q []
  let ready := config i q [] w
  have prep := (stack_basic_macros (mark D.start) init).1 Sym.one
  have ep : Function.update init (mark D.start) (.one :: init (mark D.start)) =
      config i D.start [] w := by
    funext j; rcases j with (_ | j) | j
    · rfl
    · by_cases h : j = D.start <;> simp [config,bank,init,mark,Function.update,h]
    · simp [config,init,mark,Function.update]
  rw [ep] at prep
  have sc := scan_exec D i w D.start []
  simp only [List.append_nil] at sc
  let mid := config i q w.reverse []
  have tr := stack_transfer rev (fun j : Key Q K => decide (j = .inr i)) mid
  have et : transferStore rev (fun j : Key Q K => decide (j = .inr i)) mid = ready := by
    funext j; rcases j with (_ | j) | j
    · rfl
    · rfl
    · by_cases h : j = i <;> simp [mid,ready,config,bank,transferStore,rev,h]
  rw [et,show (mid rev).length = w.length by simp [mid,config,rev,bank]] at tr
  have acc : accepts D (fun j => (ready j).head?) = true ↔ w ∈ D.accepts := by
    change _ ↔ q ∈ D.accept
    simp [accepts,ready,config,bank,mark,apply_ite]
  have pow1 : w.length+1 ≤ (w.length+1)^(d+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < w.length+1) (by omega : 1 ≤ d+1)
  have powd := Nat.pow_le_pow_right (by omega : 0 < w.length+1) (by omega : d ≤ d+1)
  have bound (n : ℕ) (hn : n ≤ C*(w.length+1)^d+1) :
      1+1+(3*w.length+1+1+(3*w.length+1+1+(1+n))) ≤ w.length^e+e := by
    apply le_trans _ (he w.length)
    have hm := Nat.mul_le_mul_left C powd
    rw [Nat.add_mul] <;> omega
  by_cases h : w ∈ D.accepts
  · obtain ⟨t,n,run,out,hn⟩ := spec w h
    have lifted := StackFrame.right_exec bank' run
    have br : (StackProg.branch (accepts D) (StackFrame.right p) (.act (fun _ _ => .keep))).Exec
        ready (Sum.elim bank' t) (1+n) := .branchTrue (acc.mpr h) lifted
    exact ⟨_,_,bound n (by omega),.seq prep (.seq sc (.seq tr br)),by simp [g,h,out]⟩
  · have br : (StackProg.branch (accepts D) (StackFrame.right p) (.act (fun _ _ => .keep))).Exec
        ready ready 2 := .branchFalse (by
          cases e : accepts D (fun j => (ready j).head?) with
          | false => rfl
          | true => exact False.elim (h (acc.mp e))) (StackProg.Exec.act _ ready)
    exact ⟨_,_,bound 1 (by omega),.seq prep (.seq sc (.seq tr br)),by simp [g,h,ready,config,hio]⟩

theorem compile_codes {α : Type} [Code α] [CodeScan.HasReader α] [Fintype K]
    (i o : K) (hio : o ≠ i) (p : StackProg K Sym) (out : α → List Sym) (C d : ℕ)
    (spec : ∀ x : α, ∃ t n, p.Exec (fun j => if j = i then Code.code x else []) t n ∧
      t o = out x ∧ n ≤ C*((Code.code x).length+1)^d) :
    ∃ g : List Sym → List Sym, PolyTimeComputable g ∧
      (∀ x, g (Code.code x) = out x) ∧ (∀ w, (¬ ∃ x : α, w = Code.code x) → g w = []) := by
  classical
  let D := CodeScan.dfa (CodeScan.HasReader.reader (α := α))
  have mem (w : List Sym) : w ∈ D.accepts ↔ ∃ x : α, Code.code x = w := by
    rw [← CodeScan.dfa_codes]; rfl
  let f := fun w => if h : ∃ x : α, Code.code x = w then out h.choose else []
  have correct (x : α) : f (Code.code x) = out x := by
    have hx : ∃ y : α, Code.code y = Code.code x := ⟨x,rfl⟩
    simp only [f,dif_pos hx]
    obtain ⟨t,n,hr,ho,_⟩ := spec hx.choose
    obtain ⟨t',n',hr',ho',_⟩ := spec x
    rw [hx.choose_spec] at hr
    rw [← ho,← ho',StackFrame.final_unique hr hr']
  obtain ⟨g,hp,yes,no⟩ := guarded_polytime D i o hio p f C d (by
    intro w hw
    obtain ⟨x,rfl⟩ := (mem w).mp hw
    rw [correct]
    obtain ⟨t,n,run,ho,ht⟩ := spec x
    refine ⟨t,n,?_,ho,ht⟩
    convert run using 1
    funext j; by_cases h : j = i <;> simp [start,h])
  refine ⟨g,hp,fun x => (yes _ ((mem _).mpr ⟨x,rfl⟩)).trans (correct x),?_⟩
  intro w hw
  apply no w
  intro hc
  obtain ⟨x,hx⟩ := (mem w).mp hc
  exact hw ⟨x,hx.symm⟩

end VHC.StackGuard


namespace VHC.YoungControl.SupportCode
open CookPvsNP
open RotatedInterval (Cell store payload interval emit)
open RotatedInterval.Cell

/-- Prefix a fixed word to a register in its original order. -/
def pushWord {K A : Type} [DecidableEq K] (r : K) : List A → StackProg K A
  | [] => .act (fun _ _ => .keep)
  | x::xs => .seq (pushWord r xs) (pushProg r x)

theorem prefix_exec {K A : Type} [DecidableEq K] (r : K) (w : List A) (s : K → List A) :
    (pushWord r w).Exec s (Function.update s r (w ++ s r)) (2*w.length+1) := by
  induction w with
  | nil =>
    simp only [List.nil_append,Function.update_eq_self,List.length_nil,Nat.mul_zero,Nat.zero_add]
    exact StackProg.Exec.act (fun (_ : K → Option A) (_ : K) => StackAct.keep) s
  | cons x xs ih =>
    have p := (stack_basic_macros r (Function.update s r (xs ++ s r))).1 x
    simpa [pushWord,Function.update_idem,Nat.mul_succ,Nat.add_assoc] using StackProg.Exec.seq ih p

private def front (special : Bool) : List ℕ := if special then [3,4,0,1] else [3,4]
private def back (special : Bool) : List ℕ := if special then [2] else [0,1,2]
private def five := List.replicate 5 Sym.one

private def machine (special : Bool) : StackProg Cell Sym :=
  .seq (copyProg count high tmp) <| .seq (pushWord high five) <|
  .seq (pushWord output (Code.code (back special))) <| .seq emit (pushWord output (payload (front special)))

theorem polytime (special : Bool) :
    ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
      (∀ m : ℕ, f (Code.code m) = Code.code (supportBallot m special)) ∧
      ∀ w, (¬ ∃ m : ℕ, w = Code.code m) → f w = [] := by
  apply StackGuard.compile_codes count output (by decide) (machine special) _ 120 2
  intro m
  let ini := fun j : Cell => if j=count then Code.code m else []
  let mid := store m m []
  have copy := stack_copy count high tmp (by decide) (by decide) (by decide) ini rfl
  have eq : Function.update ini high (ini count ++ ini high) = mid := by
    funext j; cases j <;> first | rfl | exact List.append_nil _
  rw [eq] at copy
  have hi := prefix_exec high five mid
  have eh : Function.update mid high (five ++ mid high) = store m (5+m) [] := by
    funext j; cases j <;> first | rfl | simp only [five,mid,store,Code.code,List.replicate_add,List.append_assoc,Function.update_self]
  rw [eh] at hi
  let tail := Code.code (back special)
  have bk := prefix_exec output tail (store m (5+m) [])
  have eb : Function.update (store m (5+m) []) output (tail ++ store m (5+m) [] output) =
      store m (5+m) tail := by funext j; cases j <;> first | rfl | exact List.append_nil _
  rw [eb] at bk
  obtain ⟨n,hn,run⟩ := RotatedInterval.emit_exec 5 m tail
  have fr := prefix_exec output (payload (front special)) (store 0 5 (payload (interval 5 m) ++ tail))
  have all := StackProg.Exec.seq copy (.seq hi (.seq bk (.seq run fr)))
  refine ⟨_,_,all,?_,?_⟩
  · change Function.update _ output _ output = _
    rw [Function.update_self]
    cases special <;> simp [store,front,back,tail,interval,supportBallot,payload,Code.code,List.append_assoc]
  · have len : (ini count).length=m+1 := by simp [ini,Code.code]
    have len' : (Code.code m).length=m+1 := by simp [Code.code]
    have lf : (payload (front special)).length ≤ 16 := by cases special <;> decide
    have lb : tail.length ≤ 10 := by cases special <;> decide
    rw [len,len']
    change 6*(m+1)+3+1+(2*5+1+1+(2*tail.length+1+1+(n+1+(2*(payload (front special)).length+1)))) ≤ 120*(m+1+1)^2
    simp only [pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_assoc] at hn ⊢
    omega

end VHC.YoungControl.SupportCode


namespace VHC.StackReset
open CookPvsNP
variable {K A : Type}

theorem stack_length {p : StackProg K A} {s t : K → List A} {n : ℕ}
    (run : p.Exec s t n) (j : K) : (t j).length ≤ (s j).length+n := by
  induction run with
  | act f s =>
    unfold StackProg.applyAct
    cases f (fun k => (s k).head?) j <;> simp [StackAct.apply] <;> omega
  | seq _ _ ih jh => omega
  | branchTrue _ _ ih => omega
  | branchFalse _ _ ih => omega
  | loopFalse _ => omega
  | loopTrue _ _ _ ih jh => omega

variable [Fintype K] [DecidableEq K]
private noncomputable def more (o : K) (h : K → Option A) : Bool := by
  classical exact decide (∃ j, j ≠ o ∧ (h j).isSome)
private def discard (o : K) (_ : K → Option A) (j : K) : StackAct A :=
  if j=o then .keep else .pop
noncomputable def reset (o : K) : StackProg K A := .loop (more o) (.act (discard o))
def saved (o : K) (acc : List A) (j : K) := if j=o then acc else []

theorem reset_exec (o : K) (m : ℕ) (s : K → List A) (h : ∀ j, j ≠ o → (s j).length ≤ m) :
    ∃ t ≤ 3*m+1, (reset o).Exec s (saved o (s o)) t := by
  classical
  induction m generalizing s with
  | zero =>
    have empty (j) (hj : j ≠ o) : s j = [] := List.length_eq_zero_iff.mp (by have := h j hj <;> omega)
    have e : s = saved o (s o) := by funext j; by_cases hj : j=o <;> simp_all [saved]
    have idle : ¬ ∃ j, j ≠ o ∧ ((s j).head?).isSome := by
      rintro ⟨j,hj,hactive⟩
      simp [empty j hj] at hactive
    exact ⟨1,by omega,by rw [← e]; exact .loopFalse (by simpa [more] using idle)⟩
  | succ m ih =>
    by_cases active : ∃ j, j ≠ o ∧ ((s j).head?).isSome
    · let next := StackProg.applyAct (discard o) s
      have keep : next o = s o := by simp [next,StackProg.applyAct,discard,StackAct.apply]
      have bound (j) (hj : j ≠ o) : (next j).length ≤ m := by
        have := h j hj
        simp [next,StackProg.applyAct,discard,hj,StackAct.apply] <;> omega
      obtain ⟨n,hn,q⟩ := ih next bound
      rw [keep] at q
      exact ⟨1+1+1+n,by omega,.loopTrue (by simpa [more] using active) (StackProg.Exec.act _ _) q⟩
    · have e : saved o (s o) = s := by
        funext j; by_cases hj : j=o
        · simp [saved,hj]
        · simp only [saved,if_neg hj]
          cases eq : s j with
          | nil => rfl
          | cons a l => exact False.elim (active ⟨j,hj,by simp [eq]⟩)
      rw [e]
      exact ⟨1,by omega,.loopFalse (by simpa [more] using active)⟩

/-- A transducer returning a suffix-extended output can be reused on the next
item with every work register empty. Cleanup time is independent of the output
stack's size. -/
theorem exec_then_reset (o : K) {p : StackProg K A} {s t : K → List A} {n : ℕ}
    (run : p.Exec s t n) (M : ℕ) (small : ∀ j, j ≠ o → (s j).length ≤ M) :
    ∃ k ≤ 4*n+3*M+2, (p.seq (reset o)).Exec s (saved o (t o)) k := by
  obtain ⟨k,hk,done⟩ := reset_exec o (M+n) t (fun j hj => (stack_length run j).trans (by have := small j hj <;> omega))
  exact ⟨n+1+k,by omega,.seq run done⟩

end VHC.StackReset


namespace VHC.YoungControl.VertexCode
open CookPvsNP
open RotatedInterval (payload)
open SupportCode (pushWord prefix_exec)

private abbrev V := VertexMask.Key
private abbrev G := TestGroups.Cell
abbrev K := V ⊕ G
abbrev input : K := .inl (.inr .stream)
private abbrev query : K := .inl (.inr .query)
private abbrev bits : K := .inl (.inr .bits)
private abbrev mask : K := .inr .mask
private abbrev idx : K := .inr .idx
private abbrev tmp : K := .inr .scratch
abbrev out : K := .inr .misses
private def middle (bad : Bool) : List ℕ := if bad then [1,4,0] else [1,0,4]

private def countAct (_ : K → Option Sym) (j : K) : StackAct Sym :=
  if j=bits then .pop else if j=idx then .push .one else .keep
private def more (h : K → Option Sym) := (h bits).isSome
private def countFlags : StackProg K Sym := .loop more (.act countAct)

private def stage (u : ℕ) (xs flags : List Sym) (n : ℕ) :=
  Sum.elim (VertexMask.st [.nil] [] u xs) (TestGroups.store flags n [] (Code.code [3]))

private theorem count_run (u n : ℕ) (xs flags : List Sym) :
    countFlags.Exec (stage u xs flags n) (stage u [] flags (n+xs.length)) (3*xs.length+1) := by
  induction xs generalizing n with
  | nil => exact .loopFalse (by rfl)
  | cons a xs ih =>
    have act : (StackProg.act countAct).Exec (stage u (a::xs) flags n) (stage u xs flags (n+1)) 1 := by
      convert StackProg.Exec.act _ _ using 1
      funext j; rcases j with (j|j)|j <;> cases j <;> rfl
    have h := StackProg.Exec.loopTrue (test := more) (by rfl) act (ih (n+1))
    simpa [countFlags,Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h

private def finish (bad : Bool) : StackProg G Sym :=
  .seq (pushWord .misses (payload (middle bad))) <|
  .seq (copyProg .hits .misses .scratch) (pushWord .misses (payload [2]))

private theorem finish_run (tests : List (List ℕ)) (u : ℕ) (bad : Bool) :
    let f := TestGroups.hit tests u
    let a := payload (TestGroups.group f tests.length)
    let b := payload (TestGroups.group (fun i => !(f i)) tests.length) ++ Code.code [3]
    ∃ t ≤ 6*a.length+50, ∃ dst, (finish bad).Exec (TestGroups.store [] 5 a b) dst t ∧
      dst .misses = Code.code (vertexBallot tests bad u) := by
  intro f a b
  let st := TestGroups.store [] 5 a b
  let mid := Function.update st .misses (payload (middle bad) ++ b)
  have p : (pushWord .misses (payload (middle bad))).Exec st mid _ := prefix_exec _ _ _
  have q := stack_copy TestGroups.Cell.hits TestGroups.Cell.misses TestGroups.Cell.scratch (by decide) (by decide) (by decide) mid rfl
  let qst := Function.update mid .misses (mid .hits ++ mid .misses)
  have r := prefix_exec TestGroups.Cell.misses (payload [2]) qst
  have run := StackProg.Exec.seq p (.seq q r)
  refine ⟨_,?_,_,run,?_⟩
  · have e : mid .hits=a := rfl
    have len : (payload (middle bad)).length ≤ 11 := by cases bad <;> decide
    change 2*(payload (middle bad)).length+1+1+(6*(mid .hits).length+3+1+(2*4+1)) ≤ _
    rw [e] <;> omega
  · rw [TestGroups.vertex_order]
    simp [Function.update_self,qst,mid,st,TestGroups.store,a,b,f,middle,payload,Code.code,List.append_assoc]

def machine (bad : Bool) : StackProg K Sym :=
  .seq (CutField.cut input tmp query .stop) <| .seq (StackFrame.left VertexMask.scan) <|
  .seq (pushWord idx (Code.code (5:ℕ))) <| .seq (pushWord out (Code.code [3])) <|
  .seq (copyProg bits mask tmp) <| .seq countFlags <|
  .seq (StackFrame.right TestGroups.classifier) (StackFrame.right (finish bad))

theorem machine_run (bad : Bool) (u : ℕ) (tests : List (List ℕ)) :
    ∃ dst n, (machine bad).Exec (fun j => if j=input then Code.code (u,tests) else []) dst n ∧
      dst out = Code.code (vertexBallot tests bad u) ∧ n ≤ 800*((Code.code (u,tests)).length+1)^2 := by
  let w := Code.code (u,tests)
  let src := fun j : K => if j=input then w else []
  let blank := fun _ : G => ([] : List Sym)
  let fl := (tests.map (VertexMask.bit u)).reverse
  have nf : fl.length = tests.length := by simp [fl]
  have cut := CutField.cut_at input tmp query (by decide) (by decide) (by decide) src .stop
    (List.replicate u .one) (by simp) (Code.code tests) (by simp [src,w,Code.code,List.append_assoc]) rfl
  have e : Function.update (Function.update src input (Code.code tests)) query (List.replicate u .one ++ .stop :: src query) =
      Sum.elim (VertexMask.st (Code.code tests) [] u []) blank := by
    funext j; rcases j with (j|j)|j <;> cases j <;> rfl
  rw [e] at cut
  obtain ⟨m,hm,scan⟩ := VertexMask.scan_run tests u []
  simp only [List.append_nil] at scan
  have srun := StackFrame.left_exec blank scan
  let after := Sum.elim (VertexMask.st [.nil] [] u fl) blank
  have ix := prefix_exec idx (Code.code (5:ℕ)) after
  let mid := Function.update after idx (Code.code (5:ℕ) ++ after idx)
  have back := prefix_exec out (Code.code [3]) mid
  let before := Function.update mid out (Code.code [3] ++ mid out)
  have cp := stack_copy bits mask tmp (by decide) (by decide) (by decide) before rfl
  have ec : Function.update before mask (before bits ++ before mask) = stage u fl fl 5 := by
    funext j; rcases j with (j|j)|j <;> cases j <;> first | rfl | exact List.append_nil _
  rw [ec] at cp
  have ct := count_run u 5 fl fl
  rw [nf] at ct
  let f := TestGroups.hit tests u
  obtain ⟨n,hn,cls⟩ := TestGroups.classify f tests.length [] (Code.code [3])
  rw [TestGroups.flags_eq] at cls
  simp only [List.append_nil] at cls
  let left := VertexMask.st [.nil] [] u []
  have crun := StackFrame.right_exec left cls
  obtain ⟨k,hk,dst,fin,val⟩ := finish_run tests u bad
  have frun := StackFrame.right_exec left fin
  have all := StackProg.Exec.seq cut (.seq srun (.seq ix (.seq back (.seq cp (.seq ct (.seq crun frun))))))
  refine ⟨_,_,all,val,?_⟩
  have hhit := StackReset.stack_length cls TestGroups.Cell.hits
  change (payload (TestGroups.group f tests.length)).length ≤ 0+n at hhit
  have lens (z : List (List ℕ)) : z.length ≤ (Code.code z).length := by
    induction z with
    | nil => decide
    | cons x xs ih =>
      have sh : Code.code (x::xs) = Sym.cons :: (Code.code x ++ Code.code xs) := by simp [Code.code,List.append_assoc]
      rw [sh]; simp only [List.length_cons,List.length_append] <;> omega
  have lenT := lens tests
  have hlen : w.length=u+1+(Code.code tests).length := by
    change (Code.code u ++ Code.code tests).length=_
    rw [List.length_append]; simp [Code.code]
  let L := w.length+1
  have hL : 1 ≤ L := by simp [L]
  have sq : L ≤ L*L := by simpa using Nat.mul_le_mul_left L hL
  have scanBound := hm.trans (VertexMask.scan_clock tests u)
  have sm := Nat.mul_le_mul (show 9*u+110 ≤ 119*L by dsimp [L] <;> omega)
    (show (Code.code tests).length ≤ L by dsimp [L] <;> omega)
  have cm := Nat.mul_le_mul (show 6*(5+tests.length)+16 ≤ 52*L by dsimp [L] <;> omega)
    (show tests.length ≤ L by dsimp [L] <;> omega)
  have eb : (before bits).length = tests.length := nf
  change 6*(List.replicate u Sym.one).length+8+1+(m+1+(2*6+1+1+(2*6+1+1+
    (6*(before bits).length+3+1+(3*tests.length+1+1+(n+1+k)))))) ≤ 800*L^2
  rw [eb,List.length_replicate,pow_two]
  rw [Nat.mul_assoc] at sm cm
  dsimp [f] at hhit
  omega

theorem polytime (bad : Bool) :
    ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
      (∀ x : ℕ × List (List ℕ), f (Code.code x) = Code.code (vertexBallot x.2 bad x.1)) ∧
      ∀ w, (¬ ∃ x : ℕ × List (List ℕ), w = Code.code x) → f w = [] := by
  apply StackGuard.compile_codes input out (by decide) (machine bad) _ 800 2
  exact fun ⟨u,tests⟩ => machine_run bad u tests

end VHC.YoungControl.VertexCode


namespace VHC.YoungControl.Adjacency
open CookPvsNP
inductive Cell where | stream | vkey | ukey | edges | work | tmp | first | second | found | out
  deriving DecidableEq
instance : Fintype Cell where
  elems := {.stream,.vkey,.ukey,.edges,.work,.tmp,.first,.second,.found,.out}
  complete := by intro j; cases j <;> simp
open Cell
def state (w : List Sym) (v u : ℕ) (E : List (ℕ × ℕ)) (t a b r : List Sym) : Cell → List Sym
  | .stream => w | .vkey => Code.code v | .ukey => Code.code u | .edges => Code.code E
  | .work => t | .first => a | .second => b | .found => r | .tmp | .out => []
private def mark (a b : ℕ) := if a=b then Sym.one else .stop
private def key (rev : Bool) : Cell := if rev then ukey else vkey
private def checkField (rev flag : Bool) : StackProg Cell Sym :=
  .seq (copyProg (key rev) work tmp) (UnaryCompare.compareProg stream work (if flag then first else second))

private theorem check_run (rev flag : Bool) (x v u : ℕ) (E : List (ℕ × ℕ)) (s a b r : List Sym) :
    let k := if rev then u else v
    ∃ t ≤ 3*x+9*k+22, (checkField rev flag).Exec (state (Code.code x ++ s) v u E [] a b r)
      (state s v u E [] (if flag then mark x k :: a else a) (if flag then b else mark x k :: b) r) t := by
  intro k
  let bit := if flag then first else second
  let ini := state (Code.code x ++ s) v u E [] a b r
  let base := state s v u E [] a b r
  have cp := stack_copy (key rev) work tmp (by cases rev <;> decide) (by cases rev <;> decide)
    (by decide) ini rfl
  have len : (ini (key rev)).length=k+1 := by cases rev <;> simp [ini,state,key,k,Code.code]
  obtain ⟨n,hn,cmp⟩ := UnaryCompare.compare_exec stream work bit (by decide) (by cases flag <;> decide)
    (by cases flag <;> decide) base x k s []
  have ec : Function.update ini work (ini (key rev) ++ ini work) =
      UnaryCompare.fields stream work base (UnaryCompare.digits x s) (UnaryCompare.digits k []) := by
    funext j; cases j <;> cases rev <;> first | rfl | simp [ini,key,k,state,base,UnaryCompare.fields,UnaryCompare.digits,Code.code,List.append_assoc]
  have ed : UnaryCompare.fields stream work (Function.update base bit ((if x=k then Sym.one else .stop)::base bit)) s [] =
      state s v u E [] (if flag then mark x k :: a else a) (if flag then b else mark x k :: b) r := by
    funext j; cases j <;> cases flag <;> rfl
  rw [ec,len] at cp; rw [ed] at cmp
  exact ⟨_,by omega,.seq cp cmp⟩

private def combine (h : Cell → Option Sym) : Cell → StackAct Sym
  | .first | .second => .pop
  | .found => if h first=some .one ∧ h second=some .one then .push .one else .keep
  | _ => .keep

private def row (rev : Bool) : StackProg Cell Sym :=
  .seq (popProg stream) (.seq (checkField rev true) (.seq (checkField (!rev) false) (.act combine)))
private def yes (rev : Bool) (v u : ℕ) (e : ℕ × ℕ) : Prop := e = (if rev then (u,v) else (v,u))
private instance (rev : Bool) (v u : ℕ) (e : ℕ × ℕ) : Decidable (yes rev v u e) := inferInstanceAs (Decidable (e = _))

private theorem row_run (rev : Bool) (v u : ℕ) (E : List (ℕ × ℕ)) (a b : ℕ) (s r : List Sym) :
    ∃ t ≤ 3*(a+b)+9*(v+u)+50, (row rev).Exec (state (.cons :: (Code.code (a,b) ++ s)) v u E [] [] [] r)
      (state s v u E [] [] [] (if yes rev v u (a,b) then .one :: r else r)) t := by
  let rest := Code.code b ++ s
  let w := Code.code a ++ rest
  have p : (popProg stream).Exec (state (.cons::w) v u E [] [] [] r) (state w v u E [] [] [] r) 1 := by
    convert (stack_basic_macros stream _).2.1 using 1
    funext j; cases j <;> rfl
  obtain ⟨i,hi,q⟩ := check_run rev true a v u E rest [] [] r
  let a' := mark a (if rev then u else v)
  obtain ⟨j,hj,h⟩ := check_run (!rev) false b v u E s [a'] [] r
  let b' := mark b (if !rev then u else v)
  let z := state s v u E [] [a'] [b'] r
  have c : (StackProg.act combine).Exec z (state s v u E [] [] [] (if yes rev v u (a,b) then .one::r else r)) 1 := by
    convert StackProg.Exec.act combine z using 1
    funext l; cases l <;> cases rev <;> simp [combine,StackProg.applyAct,StackAct.apply,z,state,a',b',mark,yes,Prod.mk.injEq] <;> split_ifs <;> simp_all
  have run := StackProg.Exec.seq p (.seq q (.seq h c))
  refine ⟨1+1+(i+1+(j+1+1)),?_,?_⟩
  · cases rev <;> simp at hi hj <;> omega
  · simpa [row,w,rest,show Code.code (a,b)=Code.code a++Code.code b from rfl,List.append_assoc] using run

private def more (h : Cell → Option Sym) := decide (h stream = some .cons)
private def loop (rev : Bool) := StackProg.loop more (row rev)

private theorem scan (rev : Bool) (v u : ℕ) (E L : List (ℕ × ℕ)) (r : List Sym) :
    ∃ t ≤ (9*(v+u)+55)*(Code.code L).length, ∃ flags,
      (loop rev).Exec (state (Code.code L) v u E [] [] [] r) (state [.nil] v u E [] [] [] flags) t ∧
      (flags.head?=some .one ↔ (if rev then (u,v) else (v,u)) ∈ L ∨ r.head?=some .one) := by
  induction L generalizing r with
  | nil => exact ⟨1,by change 1 ≤ _*1 <;> omega,r,.loopFalse (by rfl),by simp⟩
  | cons e L ih =>
    obtain ⟨a,b⟩ := e
    let r' := if yes rev v u (a,b) then Sym.one::r else r
    obtain ⟨i,hi,p⟩ := row_run rev v u E a b (Code.code L) r
    obtain ⟨j,hj,flags,q,prop⟩ := ih r'
    have run := StackProg.Exec.loopTrue (test := more) (show more (fun k => (state (.cons :: (Code.code (a,b) ++ Code.code L)) v u E [] [] [] r k).head?) = true from rfl) p q
    have sh : Code.code ((a,b)::L) = Sym.cons :: (Code.code (a,b) ++ Code.code L) := by simp [Code.code,List.append_assoc]
    refine ⟨1+i+1+j,?_,flags,sh ▸ run,?_⟩
    · rw [sh]; simp only [List.length_cons,List.length_append,Nat.mul_add,Nat.mul_one]
      have len : (Code.code (a,b)).length=a+b+2 := by simp [Code.code] <;> omega
      have h := Nat.mul_le_mul_right ((Code.code (a,b)).length) (show 3 ≤ 9*(v+u)+55 by omega)
      simp only [Nat.mul_add] at h hj
      omega
    · rw [prop]; by_cases y : yes rev v u (a,b) <;> simp_all [r',yes,eq_comm,or_assoc,or_left_comm]

private def flagAct (h : Cell → Option Sym) (j : Cell) : StackAct Sym :=
  if j=out then .push (if h found=some .one then .one else .stop) else .keep

def machine : StackProg Cell Sym :=
  .seq (CutField.cut stream tmp vkey .stop) <| .seq (CutField.cut stream tmp ukey .stop) <|
  .seq (copyProg stream edges tmp) <| .seq (loop false) <| .seq (popProg stream) <|
  .seq (copyProg edges stream tmp) <| .seq (loop true) (.act flagAct)

theorem machine_run (v u : ℕ) (E : List (ℕ × ℕ)) :
    let w := Code.code (v,u,E)
    ∃ dst t, machine.Exec (fun j => if j=stream then w else []) dst t ∧
      dst out = [if adjacentTo E v u then .one else .stop] ∧ t ≤ 180*(w.length+1)^2 := by
  intro w
  let word := Code.code E
  let us := Code.code u ++ word
  let src := fun j : Cell => if j=stream then w else []
  let z : Cell → List Sym := fun j => match j with
    | .stream => us | .vkey => Code.code v | _ => []
  let q : Cell → List Sym := fun j => match j with
    | .stream => word | .vkey => Code.code v | .ukey => Code.code u | _ => []
  let digs := fun a => List.replicate a Sym.one
  have cv := CutField.cut_at stream tmp vkey (by decide) (by decide) (by decide) src .stop
    (digs v) (by simp [digs]) us (by simp [src,w,us,word,digs,Code.code,List.append_assoc]) rfl
  have cu := CutField.cut_at stream tmp ukey (by decide) (by decide) (by decide) z .stop
    (digs u) (by simp [digs]) word (by simp [z,us,digs,Code.code,List.append_assoc]) rfl
  have ev : Function.update (Function.update src stream us) vkey (digs v ++ .stop :: src vkey)=z := by
    funext j; cases j <;> rfl
  have eu : Function.update (Function.update z stream word) ukey (digs u ++ .stop :: z ukey)=q := by
    funext j; cases j <;> rfl
  rw [ev] at cv; rw [eu] at cu
  have keep := stack_copy stream edges tmp (by decide) (by decide) (by decide) q rfl
  have ek : Function.update q edges (q stream ++ q edges) = state word v u E [] [] [] [] := by
    funext j; cases j <;> first | rfl | exact List.append_nil _
  rw [ek] at keep
  obtain ⟨a,ha,r,p,hit⟩ := scan false v u E E []
  obtain ⟨b,hb,f,q',hit'⟩ := scan true v u E E r
  have pop : (popProg stream).Exec (state [.nil] v u E [] [] [] r) (state [] v u E [] [] [] r) 1 := by
    convert (stack_basic_macros stream _).2.1 using 1
    funext j; cases j <;> rfl
  let mid := state [] v u E [] [] [] r
  have back := stack_copy edges stream tmp (by decide) (by decide) (by decide) mid rfl
  have copyEq : Function.update mid stream (mid edges ++ mid stream) = state word v u E [] [] [] r := by
    funext j; cases j <;> first | rfl | exact List.append_nil _
  rw [copyEq] at back
  let finalSt := state [.nil] v u E [] [] [] f
  have all := StackProg.Exec.seq cv (.seq cu (.seq keep (.seq p (.seq pop (.seq back (.seq q' (StackProg.Exec.act flagAct finalSt)))))))
  refine ⟨_,_,all,?_,?_⟩
  · simp only [if_false,if_true,List.head?_nil,reduceCtorEq,or_false] at hit hit'
    change [if f.head?=some .one then Sym.one else .stop] = _
    have iff : f.head?=some .one ↔ adjacentTo E v u = true := by
      rw [hit',hit]; simp [adjacentTo,or_comm]
    by_cases yes : f.head?=some .one
    · simp [yes,iff.mp yes]
    · have neg : adjacentTo E v u = false := by cases he : adjacentTo E v u with
        | false => rfl
        | true => exact False.elim (yes (iff.mpr he))
      simp [yes,neg]
  · let L := w.length+1
    have len : L=v+u+word.length+3 := by
      change (Code.code v ++ (Code.code u ++ word)).length+1=_
      simp [Code.code] <;> omega
    have am := Nat.mul_le_mul (show 9*(v+u)+55 ≤ 64*L by omega) (show word.length ≤ L by omega)
    change a ≤ (9*(v+u)+55)*word.length at ha
    change b ≤ (9*(v+u)+55)*word.length at hb
    have one : L ≤ L*L := by simpa using Nat.mul_le_mul_left L (show 1≤L by omega)
    rw [Nat.mul_assoc] at am
    change 6*(digs v).length+8+1+(6*(digs u).length+8+1+(6*word.length+3+1+(a+1+(1+1+
      (6*word.length+3+1+(b+1+1)))))) ≤ 180*L^2
    simp only [digs,List.length_replicate,pow_two] <;> omega

theorem polytime : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
    (∀ x : ℕ × ℕ × List (ℕ × ℕ), f (Code.code x) = [if adjacentTo x.2.2 x.1 x.2.1 then .one else .stop]) ∧
    ∀ w, (¬ ∃ x : ℕ × ℕ × List (ℕ × ℕ), w=Code.code x) → f w=[] :=
  StackGuard.compile_codes stream out (by decide) machine _ 180 2 (fun ⟨v,u,E⟩ => machine_run v u E)

end VHC.YoungControl.Adjacency


namespace VHC.YoungControl.VertexWorker
open CookPvsNP
abbrev K := Adjacency.Cell ⊕ VertexCode.K
abbrev graph : K := .inl .stream
abbrev test : K := .inr VertexCode.input
abbrev result : K := .inr VertexCode.out

def initial (a b : List Sym) : K → List Sym :=
  Sum.elim (fun i => if i=Adjacency.Cell.stream then a else [])
    (fun j => if j=VertexCode.input then b else [])

private def flag (h : K → Option Sym) := decide (h (.inl .out) = some Sym.one)
private def work : StackProg K Sym :=
  .seq (StackFrame.left Adjacency.machine)
    (.branch flag (StackFrame.right (VertexCode.machine true)) (StackFrame.right (VertexCode.machine false)))
noncomputable def machine : StackProg K Sym := work.seq (StackReset.reset result)

theorem run (v u : ℕ) (E : List (ℕ × ℕ)) (ts : List (List ℕ)) (M : ℕ)
    (a : (Code.code (v,u,E)).length+1 ≤ M) (b : (Code.code (u,ts)).length+1 ≤ M) :
    ∃ k ≤ 4000*M^2, machine.Exec (initial (Code.code (v,u,E)) (Code.code (u,ts)))
      (StackReset.saved result (Code.code (vertexBallot ts (adjacentTo E v u) u))) k := by
  let left := fun j => if j=Adjacency.Cell.stream then Code.code (v,u,E) else []
  let right := fun j => if j=VertexCode.input then Code.code (u,ts) else []
  let bad := adjacentTo E v u
  obtain ⟨l,n,adj,decision,hn⟩ := Adjacency.machine_run v u E
  obtain ⟨r,m,rank,out,hm⟩ := VertexCode.machine_run bad u ts
  have L := StackFrame.left_exec right adj
  have R := StackFrame.right_exec l rank
  have branch : (StackProg.branch flag (StackFrame.right (VertexCode.machine true))
      (StackFrame.right (VertexCode.machine false))).Exec (Sum.elim l right) (Sum.elim l r) (1+m) := by
    cases h : bad with
    | true =>
      apply StackProg.Exec.branchTrue
      · change decide ((l .out).head? = some Sym.one) = true
        simpa [bad] using (show decide ((l .out).head? = some Sym.one) = true by rw [decision]; change decide (([if bad then _ else _] : List Sym).head? = some Sym.one) = true; rw [h]; rfl)
      · simpa [h] using R
    | false =>
      apply StackProg.Exec.branchFalse
      · change decide ((l .out).head? = some Sym.one) = false
        rw [decision]; change decide (([if bad then _ else _] : List Sym).head? = some Sym.one) = false
        rw [h]; rfl
      · simpa [h] using R
  have full := StackProg.Exec.seq L branch
  obtain ⟨k,hk,rr⟩ := StackReset.exec_then_reset result full M (by
    intro j hj; rcases j with j|j
    · change (if j=Adjacency.Cell.stream then Code.code (v,u,E) else []).length ≤ M
      split <;> simp_all <;> omega
    · change (if j=VertexCode.input then Code.code (u,ts) else []).length ≤ M
      split <;> simp_all <;> omega)
  change (StackProg.seq _ _).Exec _ (StackReset.saved result (r VertexCode.out)) k at rr
  rw [out] at rr
  have ha := hn.trans (Nat.mul_le_mul_left 180 (Nat.pow_le_pow_left a 2))
  have hb := hm.trans (Nat.mul_le_mul_left 800 (Nat.pow_le_pow_left b 2))
  have mono : M ≤ M^2 := by simpa using Nat.pow_le_pow_right (by omega : 0<M) (by decide : 1≤2)
  exact ⟨k,by omega,rr⟩

end VHC.YoungControl.VertexWorker


namespace VHC.GateOutput
open CookPvsNP YoungControl
variable {K : Type} [DecidableEq K]

inductive Part (K : Type) where
  | symbol (a : Sym)
  | field (j : K)

def word (st : K → List Sym) : Part K → List Sym
  | .symbol a => [a]
  | .field j => st j

def build (out tmp : K) : List (Part K) → StackProg K Sym
  | [] => .act fun _ _ => .keep
  | .symbol a :: xs => .seq (build out tmp xs) (pushProg out a)
  | .field j :: xs => .seq (build out tmp xs) (copyProg j out tmp)

def safe (out tmp : K) : Part K → Prop
  | .symbol _ => True
  | .field j => j ≠ out ∧ j ≠ tmp

theorem build_exec (out tmp : K) (hot : out ≠ tmp) (xs : List (Part K)) (st : K → List Sym)
    (ht : st tmp = []) (legal : ∀ x ∈ xs, safe out tmp x) :
    ∃ n ≤ 6*(xs.flatMap (word st)).length + 4*xs.length + 1,
      (build out tmp xs).Exec st
        (Function.update st out (xs.flatMap (word st) ++ st out)) n := by
  induction xs with
  | nil =>
    refine ⟨1,by simp,?_⟩
    have h : (StackProg.act fun (_ : K → Option Sym) (_ : K) => StackAct.keep).Exec st st 1 :=
      StackProg.Exec.act _ st
    simpa [build] using h
  | cons x xs ih =>
    obtain ⟨n,hn,h⟩ := ih (fun y hy => legal y (List.mem_cons_of_mem _ hy))
    let t := Function.update st out (xs.flatMap (word st) ++ st out)
    have ht' : t tmp = [] := by simp [t,Ne.symm hot,ht]
    cases x with
    | symbol a =>
      have put := (stack_basic_macros out t).1 a
      have run := StackProg.Exec.seq h put
      refine ⟨n+1+1,by simp [word,Nat.mul_add] at * <;> omega,?_⟩
      simpa [build,t,word,Function.update_idem] using run
    | field j =>
      have hj := legal (.field j) (by simp)
      obtain ⟨hjo,hjt⟩ := hj
      have cp := stack_copy j out tmp hjo hjt hot t ht'
      have run := StackProg.Exec.seq h cp
      refine ⟨n+1+(6*(t j).length+3),by simp [word,t,hjo,Nat.mul_add] at * <;> omega,?_⟩
      simpa [build,t,word,hjo,List.append_assoc,Function.update_idem] using run

open Part in
def gateRecipe (v u edges k p a : K) : List (Part K) :=
  [symbol .cons,field a,symbol .cons,symbol .one,field a,field v,field u,
   symbol .cons,field a,symbol .one,field a,symbol .cons,field a,field p,field edges,
   field k,field a]

theorem gateRecipe_word (V U : List ℕ) (E : List (ℕ × ℕ)) (k p a : ℕ)
    (v u edges budget pref fresh : K) (st : K → List Sym)
    (hv : st v = Code.code V) (hu : st u = Code.code U) (he : st edges = Code.code E)
    (hk : st budget = Code.code k) (hp : st pref = Code.code p) (ha : st fresh = Code.code a) :
    (gateRecipe v u edges budget pref fresh).flatMap (word st) =
      Code.code (a::(a+1)::V,U,(a,a+1)::(a,p)::E,k,a) := by
  have natSucc : Code.code (a+1) = Sym.one :: Code.code a := by
    change List.replicate (a+1) Sym.one ++ [.stop] = .one :: (List.replicate a .one ++ [.stop])
    simp [List.replicate_succ]
  have enc {T : Type} [Code T] (x : T) (xs : List T) :
      Code.code (x::xs) = Sym.cons :: Code.code x ++ Code.code xs := by
    change ((x::xs).flatMap (fun y => Sym.cons :: Code.code y) ++ [Sym.nil]) = _
    simp [Code.code,List.append_assoc]
  have pair {T S : Type} [Code T] [Code S] (x : T) (y : S) : Code.code (x,y) = Code.code x ++ Code.code y := rfl
  simp [gateRecipe,word,hv,hu,he,hk,hp,ha,pair,enc,natSucc,List.append_assoc]

end VHC.GateOutput


namespace VHC.YoungControl.VertexListScan
open CookPvsNP
inductive Outer where | stream | vkey | edges | tests | key | tmp | acc
  deriving DecidableEq
open Outer
instance : Fintype Outer where
  elems := {stream,vkey,edges,tests,key,tmp,acc}
  complete := by intro j; cases j <;> simp
abbrev K := Outer ⊕ VertexWorker.K
abbrev g : K := .inr VertexWorker.graph
abbrev t : K := .inr VertexWorker.test
abbrev o : K := .inr VertexWorker.result
def bank (w v e ts u a : List Sym) : Outer → List Sym
  | .stream => w | .vkey => v | .edges => e | .tests => ts | .key => u | .tmp => [] | .acc => a
def st (w v e ts u a : List Sym) : K → List Sym := Sum.elim (bank w v e ts u a) (fun _ => [])
private def ga : List (GateOutput.Part K) := [.field (.inl vkey),.field (.inl key),.field (.inl edges)]
private def ta : List (GateOutput.Part K) := [.field (.inl key),.field (.inl tests)]
private def emit : StackProg K Sym := .seq (pushProg (.inl acc) .cons)
  (.seq (transferProg o (fun k => decide (k=.inl acc))) (transferProg (.inl key) (fun _ => false)))
noncomputable def step : StackProg K Sym :=
  .seq (popProg (.inl stream)) <| .seq (CutField.cut (.inl stream) (.inl tmp) (.inl key) .stop) <|
  .seq (GateOutput.build g (.inl tmp) ga) <| .seq (GateOutput.build t (.inl tmp) ta) <|
  .seq (StackFrame.right VertexWorker.machine) emit

theorem step_exec (v u : ℕ) (E : List (ℕ × ℕ)) (ts : List (List ℕ)) (tail a : List Sym) (M : ℕ)
    (ha : (Code.code (v,u,E)).length+1 ≤ M) (hb : (Code.code (u,ts)).length+1 ≤ M) :
    ∃ n ≤ 16200*M^2, step.Exec
      (st (.cons :: (Code.code u ++ tail)) (Code.code v) (Code.code E) (Code.code ts) [] a)
      (st tail (Code.code v) (Code.code E) (Code.code ts) []
        ((Code.code (vertexBallot ts (adjacentTo E v u) u)).reverse ++ .cons :: a)) n := by
  let ctx := fun w k => st w (Code.code v) (Code.code E) (Code.code ts) k a
  let src := ctx (.cons :: (Code.code u ++ tail)) []
  have pop := (stack_basic_macros (.inl stream : K) src).2.1
  have ep : Function.update src (.inl stream) (src (.inl stream)).tail = ctx (Code.code u ++ tail) [] := by
    funext j; rcases j with j|j; · cases j <;> rfl
    rfl
  rw [ep] at pop
  let z := List.replicate u Sym.one
  have cut := CutField.cut_at (.inl stream : K) (.inl tmp) (.inl key) (by decide) (by decide) (by decide)
    (ctx (Code.code u ++ tail) []) .stop z (by simp [z]) tail (by change (z++[Sym.stop])++tail=_; simp) rfl
  let mid := ctx tail (Code.code u)
  have ec : Function.update (Function.update (ctx (Code.code u ++ tail) []) (.inl stream) tail) (.inl key)
      (z ++ .stop :: ctx (Code.code u ++ tail) [] (.inl key)) = mid := by
    funext j; rcases j with j|j; · cases j <;> rfl
    rfl
  rw [ec] at cut
  let A := Code.code (v,u,E)
  let B := Code.code (u,ts)
  let ext := bank tail (Code.code v) (Code.code E) (Code.code ts) (Code.code u) a
  obtain ⟨i,hi,gr⟩ := GateOutput.build_exec g (.inl tmp) (by decide) ga mid rfl (by
    intro x hx; simp [ga] at hx; rcases hx with rfl|rfl|rfl <;> simp [GateOutput.safe,g,t])
  have ag : ga.flatMap (GateOutput.word mid) = A := by simp [ga,mid,ctx,st,bank,GateOutput.word,A,Code.code]
  rw [ag,show mid g=[] by rfl,List.append_nil] at gr
  let mid' := Function.update mid g A
  obtain ⟨j,hj,te⟩ := GateOutput.build_exec t (.inl tmp) (by decide) ta mid' rfl (by
    intro x hx; simp [ta] at hx; rcases hx with rfl|rfl <;> simp [GateOutput.safe,g,t])
  have atest : ta.flatMap (GateOutput.word mid') = B := by
    change Code.code u ++ (Code.code ts ++ []) = _; simp [B,Code.code]
  rw [atest,show mid' t=[] by rfl,List.append_nil] at te
  have both : Function.update mid' t B = Sum.elim ext (VertexWorker.initial A B) := by
    funext k; rcases k with k|(k|k)
    · rfl
    · by_cases h : k=Adjacency.Cell.stream
      · subst k; rfl
      · have hg : (Sum.inr (Sum.inl k) : K) ≠ g := fun e => h (Sum.inl.inj (Sum.inr.inj e))
        change mid' (.inr (.inl k)) = (if k=Adjacency.Cell.stream then A else [])
        simp only [mid',Function.update_of_ne hg,if_neg h]; rfl
    · by_cases h : k=VertexCode.input
      · subst k; rfl
      · have ht : (Sum.inr (Sum.inr k) : K) ≠ t := fun e => h (Sum.inr.inj (Sum.inr.inj e))
        rw [Function.update_of_ne ht]
        change [] = (if k=VertexCode.input then B else [])
        rw [if_neg h]
  rw [both] at te
  obtain ⟨k,hk,work⟩ := VertexWorker.run v u E ts M ha hb
  have lifted := StackFrame.right_exec ext work
  let Y := Code.code (vertexBallot ts (adjacentTo E v u) u)
  let done := Sum.elim ext (StackReset.saved VertexWorker.result Y)
  have pu := (stack_basic_macros (.inl acc : K) done).1 Sym.cons
  let pushed := Function.update done (.inl acc) (.cons :: a)
  have move := stack_transfer o (fun k => decide (k=.inl acc)) pushed
  let moved := transferStore o (fun k => decide (k=.inl acc)) pushed
  have clear := stack_transfer (.inl key) (fun _ : K => false) moved
  have endEq : transferStore (.inl key) (fun _ => false) moved =
      st tail (Code.code v) (Code.code E) (Code.code ts) [] (Y.reverse ++ .cons::a) := by
    funext k; rcases k with k|k
    · cases k <;> rfl
    · by_cases h : k=VertexWorker.result
      · subst k; rfl
      · have hh : (Sum.inr k : K) ≠ o := fun e => h (Sum.inr.inj e)
        change transferStore o (fun z => decide (z=.inl acc)) pushed (.inr k) = []
        unfold transferStore; rw [if_neg hh]
        change StackReset.saved VertexWorker.result Y k = []; exact if_neg h
  rw [endEq] at clear
  have total := StackProg.Exec.seq pop (.seq cut (.seq gr (.seq te (.seq lifted (.seq pu (.seq move clear))))))
  refine ⟨_,?_,total⟩
  have len := StackReset.stack_length work VertexWorker.result
  change (StackReset.saved VertexWorker.result Y VertexWorker.result).length ≤ 0+k at len
  simp [StackReset.saved] at len
  have keylen : (moved (.inl key)).length = u+1 := by change (Code.code u).length=_; simp [Code.code]
  have ol : (pushed o).length = Y.length := rfl
  have um : u+1 ≤ M := by
    change (Code.code u ++ Code.code ts).length+1 ≤ M at hb
    simp only [List.length_append] at hb
    have h : (Code.code u).length=u+1 := by simp [Code.code]
    omega
  rw [ag] at hi; rw [atest] at hj
  change i ≤ 6*A.length+4*3+1 at hi
  change j ≤ 6*B.length+4*2+1 at hj
  change A.length+1≤M at ha
  change B.length+1≤M at hb
  have mono : M≤M^2 := by simpa using Nat.pow_le_pow_right (by omega : 0<M) (by decide : 1≤2)
  change 1+1+(6*z.length+8+1+(i+1+(j+1+(k+1+(1+1+(3*(pushed o).length+1+1+(3*(moved (.inl key)).length+1))))))) ≤ 16200*M^2
  rw [ol,keylen]; simp only [z,List.length_replicate] <;> omega

def vertexRows (v : ℕ) (E : List (ℕ × ℕ)) (ts : List (List ℕ)) (us : List ℕ) :=
  us.map (fun u => vertexBallot ts (adjacentTo E v u) u)

def payload (ls : List (List ℕ)) := ls.flatMap (fun l => Sym.cons :: Code.code l)
private def more (h : K → Option Sym) := decide (h (.inl stream) = some Sym.cons)
noncomputable def scan : StackProg K Sym := .loop more step

theorem run (v : ℕ) (E : List (ℕ × ℕ)) (ts : List (List ℕ)) (us : List ℕ) (a : List Sym) (M : ℕ)
    (ha : ∀ u ∈ us, (Code.code (v,u,E)).length+1 ≤ M)
    (hb : ∀ u ∈ us, (Code.code (u,ts)).length+1 ≤ M) :
    ∃ n ≤ (16200*M^2+2)*us.length+1, scan.Exec
      (st (Code.code us) (Code.code v) (Code.code E) (Code.code ts) [] a)
      (st [.nil] (Code.code v) (Code.code E) (Code.code ts) []
        ((payload (vertexRows v E ts us)).reverse ++ a)) n := by
  induction us generalizing a with
  | nil => exact ⟨1,by simp,.loopFalse (by rfl)⟩
  | cons u us ih =>
    let l := vertexBallot ts (adjacentTo E v u) u
    have shape : Code.code (u::us) = Sym.cons :: (Code.code u ++ Code.code us) := by simp [Code.code,List.append_assoc]
    obtain ⟨k,hk,one⟩ := step_exec v u E ts (Code.code us) a M (ha u (by simp)) (hb u (by simp))
    obtain ⟨n,hn,rest⟩ := ih ((Code.code l).reverse ++ .cons::a)
      (fun x h => ha x (List.mem_cons_of_mem _ h)) (fun x h => hb x (List.mem_cons_of_mem _ h))
    let start := st (.cons :: (Code.code u ++ Code.code us)) (Code.code v) (Code.code E) (Code.code ts) [] a
    have e := StackProg.Exec.loopTrue (test := more) (show more (fun j => (start j).head?) = true by rfl) one rest
    refine ⟨1+k+1+n,?_,?_⟩
    · simp only [List.length_cons,Nat.mul_succ] <;> omega
    · simpa [scan,payload,vertexRows,l,shape,List.reverse_append,List.append_assoc] using e

end VHC.YoungControl.VertexListScan


namespace VHC.YoungControl.VertexListParse
open CookPvsNP VertexListScan VertexListScan.Outer
private abbrev i : K := .inl stream
private abbrev a : K := .inl acc
private abbrev target : K := .inl tests
private def moveAct (h : K → Option Sym) (j : K) : StackAct Sym :=
  if j=i then .pop else if j=a then (h i).elim .keep .push else .keep
private def byte : StackProg K Sym := .act moveAct
private def beforeNil (h : K → Option Sym) := decide (h i ≠ some Sym.nil)
private def more (h : K → Option Sym) := decide (h i = some Sym.cons)
private def row : StackProg K Sym := .seq byte (.seq (.loop beforeNil byte) byte)
def parse : StackProg K Sym := .seq (.loop more row) <| .seq (popProg i) <|
  .seq (pushProg target .nil) (transferProg a (fun k => decide (k=target)))

private theorem byte_run (x : Sym) (w v e b : List Sym) :
    byte.Exec (st (x::w) v e [] [] b) (st w v e [] [] (x::b)) 1 := by
  unfold byte
  convert StackProg.Exec.act moveAct _ using 1
  funext k; rcases k with k|k; · cases k <;> rfl
  rfl

private theorem takeRow (pre tail v e acc : List Sym) (hn : Sym.nil ∉ pre) :
    (StackProg.loop beforeNil byte).Exec (st (pre ++ .nil :: tail) v e [] [] acc)
      (st (.nil::tail) v e [] [] (pre.reverse ++ acc)) (3*pre.length+1) := by
  induction pre generalizing acc with
  | nil => exact .loopFalse (by rfl)
  | cons h xs ih =>
    have hx : h ≠ .nil := fun he => hn (by simp [he])
    have ok : beforeNil (fun j => ((st ((h::xs) ++ .nil :: tail) v e [] [] acc) j).head?) = true := by
      change decide (some h ≠ some Sym.nil) = true; simp [hx]
    have r := StackProg.Exec.loopTrue ok (byte_run h (xs ++ .nil::tail) v e acc)
      (ih (h::acc) (fun hh => hn (List.mem_cons_of_mem _ hh)))
    simpa [Nat.mul_succ,List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using r

theorem run (ts : List (List ℕ)) (tail v e : List Sym) :
    ∃ n ≤ 20*(Code.code ts).length+15, parse.Exec
      (st (Code.code ts ++ tail) v e [] [] [])
      (st tail v e (Code.code ts) [] []) n := by
  have lp (ls : List (List ℕ)) (b : List Sym) :
      ∃ n ≤ 10*(Code.code ls).length, (StackProg.loop more row).Exec (st (Code.code ls ++ tail) v e [] [] b)
        (st (.nil::tail) v e [] [] ((payload ls).reverse ++ b)) n := by
    induction ls generalizing b with
    | nil => exact ⟨1,by decide,.loopFalse (by rfl)⟩
    | cons x xs ih =>
      let pre := x.flatMap (fun a => Sym.cons :: Code.code a)
      let rest := Code.code xs ++ tail
      have shape : Code.code (x::xs) = .cons :: (pre ++ .nil :: Code.code xs) := by simp [pre,Code.code,List.append_assoc]
      have p := byte_run .cons (pre ++ .nil::rest) v e b
      have q := takeRow pre rest v e (.cons::b) (by simp [pre,Code.code])
      have u := byte_run .nil rest v e (pre.reverse ++ .cons::b)
      obtain ⟨k,hk,rec⟩ := ih (.nil::(pre.reverse ++ .cons::b))
      have r := StackProg.Exec.loopTrue (test := more) (show more (fun j => (st (.cons::(pre ++ .nil::rest)) v e [] [] b j).head?) = true by rfl)
        (StackProg.Exec.seq p (.seq q u)) rec
      refine ⟨1+(1+1+(3*pre.length+1+1+1))+1+k,?_,?_⟩
      · rw [shape]; simp [Nat.mul_add] <;> omega
      · have sh : Code.code x = pre ++ [.nil] := rfl
        simpa [row,shape,sh,payload,rest,List.append_assoc,List.reverse_append] using r
  obtain ⟨k,hk,rr⟩ := lp ts []
  simp only [List.append_nil] at rr
  let z := (payload ts).reverse
  let s := st (.nil::tail) v e [] [] z
  have pop := (stack_basic_macros i s).2.1
  have ep : Function.update s i (s i).tail = st tail v e [] [] z := by
    funext k; rcases k with j|j; · cases j <;> rfl
    rfl
  rw [ep] at pop
  have pu := (stack_basic_macros target (st tail v e [] [] z)).1 Sym.nil
  let mp := Function.update (st tail v e [] [] z) target [Sym.nil]
  have tr := stack_transfer a (fun k => decide (k=target)) mp
  have eq : transferStore a (fun k => decide (k=target)) mp = st tail v e (Code.code ts) [] [] := by
    funext k; rcases k with j|j
    · cases j <;> first | rfl | skip
      change (payload ts).reverse.reverse ++ [.nil] = _; rw [List.reverse_reverse]; rfl
    · rfl
  rw [eq] at tr
  have all := StackProg.Exec.seq rr (.seq pop (.seq pu tr))
  refine ⟨_,?_,all⟩
  have len : (mp a).length = (payload ts).length := List.length_reverse
  have size : (Code.code ts).length=(payload ts).length+1 := by change (payload ts++[Sym.nil]).length=_; simp
  rw [len] <;> omega

end VHC.YoungControl.VertexListParse


namespace VHC.YoungControl.VertexListCode
open CookPvsNP VertexListScan VertexListScan.Outer
private abbrev i : K := .inl stream
private abbrev j : K := .inl tmp
private abbrev vreg : K := .inl vkey
private abbrev ereg : K := .inl edges
private abbrev o : K := .inl key
private abbrev a : K := .inl acc

private noncomputable def machine : StackProg K Sym :=
  .seq (CutField.cut i j vreg .stop) <| .seq (CutField.cut i j ereg .nil) <|
  .seq VertexListParse.parse <| .seq scan <| .seq (pushProg o .nil) (transferProg a (fun k => decide (k=o)))

theorem polytime : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
    (∀ x : ℕ × List (ℕ × ℕ) × List (List ℕ) × List ℕ, f (Code.code x) =
      Code.code (x.2.2.2.map (fun u => vertexBallot x.2.2.1 (adjacentTo x.2.1 x.1 u) u))) ∧
    ∀ w, (¬ ∃ x : ℕ × List (ℕ × ℕ) × List (List ℕ) × List ℕ, w=Code.code x) → f w=[] := by
  apply StackGuard.compile_codes i o (by decide) machine _ 66000 3
  rintro ⟨v,E,ts,us⟩
  let w := Code.code (v,E,ts,us)
  let digits := List.replicate v Sym.one
  let es := E.flatMap (fun x => Sym.cons :: Code.code x)
  let vword := Code.code v
  let eword := Code.code E
  let testword := Code.code ts
  let uword := Code.code us
  let tail := testword ++ uword
  let M := w.length+1
  have size : M = vword.length + eword.length + testword.length + uword.length + 1 := by
    change (vword ++ (eword ++ (testword ++ uword))).length+1=_; simp [Nat.add_assoc]
  have fl : Sym.nil ∉ es := by simp [es,Code.code]
  have ve : vword=digits++[Sym.stop] := rfl
  have ee : eword=es++[Sym.nil] := rfl
  let init := st w [] [] [] [] []
  have vc := CutField.cut_at i j vreg (by decide) (by decide) (by decide) init .stop digits
    (by simp [digits]) (eword++tail) (by change (digits++[Sym.stop])++(eword++tail)=_; simp) rfl
  let mid := st (eword++tail) vword [] [] [] []
  have eqv : Function.update (Function.update init i (eword++tail)) vreg (digits++ .stop :: init vreg) = mid := by
    funext k; rcases k with k|k; · cases k <;> rfl
    rfl
  rw [eqv] at vc
  have ec := CutField.cut_at i j ereg (by decide) (by decide) (by decide) mid .nil es fl tail
    (by change (es++[Sym.nil])++_=_; simp) rfl
  have eqe : Function.update (Function.update mid i tail) ereg (es++ .nil :: mid ereg) = st tail vword eword [] [] [] := by
    funext k; rcases k with k|k; · cases k <;> rfl
    rfl
  rw [eqe] at ec
  obtain ⟨m,hm,tests⟩ := VertexListParse.run ts uword vword eword
  have bound (xs : List ℕ) : xs.length ≤ (Code.code xs).length ∧
      ∀ u ∈ xs, (Code.code u).length ≤ (Code.code xs).length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have eq : Code.code (x::xs)=Sym.cons::(Code.code x++Code.code xs) := by simp [Code.code,List.append_assoc]
      rw [eq]; simp only [List.length_cons,List.length_append,List.mem_cons]
      constructor
      · omega
      · intro z h; rcases h with rfl|h
        · omega
        · have := ih.2 z h <;> omega
  have hu := (bound us).1
  change us.length≤uword.length at hu
  obtain ⟨n,hn,vr⟩ := VertexListScan.run v E ts us [] M
    (by intro u h; have b := (bound us).2 u h; change (Code.code u).length≤uword.length at b
        change (vword++(Code.code u++eword)).length+1≤M; simp only [List.length_append] <;> omega)
    (by intro u h; have b := (bound us).2 u h; change (Code.code u).length≤uword.length at b
        change (Code.code u++testword).length+1≤M; simp only [List.length_append] <;> omega)
  simp only [List.append_nil] at vr
  let y := payload (vertexRows v E ts us)
  let z := st [.nil] vword eword testword [] y.reverse
  have pp := (stack_basic_macros o z).1 Sym.nil
  let pushed := Function.update z o [Sym.nil]
  have tr := stack_transfer a (fun k => decide (k=o)) pushed
  have len := StackReset.stack_length vr a
  change y.reverse.length ≤ 0+n at len
  have ini : init = fun k => if k=i then w else [] := by
    funext k; rcases k with k|k; · cases k <;> rfl
    rfl
  rw [ini] at vc
  have all := StackProg.Exec.seq vc (.seq ec (.seq tests (.seq vr (.seq pp tr))))
  refine ⟨_,_,all,?_,?_⟩
  · change y.reverse.reverse ++ [.nil] = _
    rw [List.reverse_reverse]; rfl
  · have h₁ : es.length+1=eword.length := by rw [ee]; simp
    have h₂ : digits.length+1=vword.length := by rw [ve]; simp
    have h₃ := hn.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left (16200*M^2+2) (show us.length≤M by omega)) 1)
    rw [show (16200*M^2+2)*M = 16200*M^3+2*M by rw [Nat.add_mul,Nat.mul_assoc,← Nat.pow_succ]] at h₃
    have mono : M ≤ M^3 := by simpa using Nat.pow_le_pow_right (by omega : 0<M) (by decide : 1≤3)
    change m ≤ 20*testword.length+15 at hm
    change 6*digits.length+8+1+(6*es.length+8+1+(m+1+(n+1+(1+1+(3*y.reverse.length+1))))) ≤ 66000*M^3
    omega

end VHC.YoungControl.VertexListCode

open VHC VHC.YoungControl CookPvsNP
theorem solution : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
    (∀ x : ℕ × List (ℕ × ℕ) × List (List ℕ) × List ℕ, f (Code.code x) =
      Code.code (x.2.2.2.map (fun u => vertexBallot x.2.2.1 (adjacentTo x.2.1 x.1 u) u))) ∧
    ∀ w, (¬ ∃ x : ℕ × List (ℕ × ℕ) × List (List ℕ) × List ℕ, w=Code.code x) → f w=[] := VertexListCode.polytime
