-- Prove2me | solution 1 for Kernelization.polynomial_unary_budget_with_input_backup
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T18:13:33.615455+00:00
-- url     : https://prove2.me/submissions/cbb76aad-e4b4-40db-b706-a2f63f147f41

import Mathlib

section -- KernelStackScan


namespace Kernelization.StackScan

open Turing

variable {K A L : Type} [DecidableEq K]

abbrev State (K A : Type) := K → List A
abbrev Stmt (K A L : Type) := TM2.Stmt (fun _ : K => A) L (Option A)
abbrev Cfg (K A L : Type) := TM2.Cfg (fun _ : K => A) L (Option A)
abbrev Writes (K A : Type) := List (K × (A → A))

def atLabel (l : L) (s : State K A) : Cfg K A L :=
  ⟨some l, none, s⟩

def advance (l : L) : Stmt K A L :=
  .load (fun _ => none) (.goto (fun _ => l))

def pushes (seed : A) : Writes K A → Stmt K A L → Stmt K A L
  | [],q => q
  | (k,f)::ws,q => .push k (fun v => f (v.getD seed)) (pushes seed ws q)

def writePrefix : Writes K A → A → K → List A
  | [],_,_ => []
  | (k,f)::ws,a,j => writePrefix ws a j ++ (if j=k then [f a] else [])

theorem writePrefix_empty_of_absent {ws : Writes K A} {i : K}
    (h : ∀ p ∈ ws, p.1 ≠ i) (a : A) : writePrefix ws a i = [] := by
  induction ws with
  | nil => rfl
  | cons p ps ih =>
    have hp := h p (List.mem_cons_self ..)
    have hps : ∀ q ∈ ps, q.1 ≠ i := fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp [writePrefix,ih hps,Ne.symm hp]

theorem eval_pushes (seed a : A) (ws : Writes K A) (q : Stmt K A L) (s : State K A) :
    TM2.stepAux (pushes seed ws q) (some a) s =
      TM2.stepAux q (some a) (fun j => writePrefix ws a j ++ s j) := by
  induction ws generalizing s with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨k,f⟩ := p
    simp only [pushes,TM2.stepAux, Option.getD_some, ih, writePrefix]
    congr 1
    funext j
    by_cases hj : j = k
    · subst j
      simp [List.append_assoc]
    · simp [Function.update_of_ne hj,hj]

def scan (seed : A) (i : K) (ws : Writes K A) (loop exit : L) : Stmt K A L :=
  .pop i (fun _ v => v) (.branch Option.isSome
    (pushes seed ws (advance loop)) (advance exit))

def nextStore (i : K) (ws : Writes K A) (xs : List A) (s : State K A) : State K A :=
  fun j => if j=i then [] else xs.reverse.flatMap (fun a => writePrefix ws a j) ++ s j

abbrev Iterates (step : Cfg K A L → Option (Cfg K A L)) (n : ℕ) (a b : Cfg K A L) :=
  (flip Option.bind step)^[n] (some a) = some b

theorem Iterates.prepend {step : Cfg K A L → Option (Cfg K A L)}
    {a b c : Cfg K A L} {n : ℕ}
    (h : step a = some b) (hs : Iterates step n b c) : Iterates step (n+1) a c := by
  unfold Iterates at hs ⊢
  rw [Function.iterate_succ_apply]
  change (flip Option.bind step)^[n] (step a) = some c
  rwa [h]

theorem Iterates.trans {step : Cfg K A L → Option (Cfg K A L)}
    {a b c : Cfg K A L} {n m : ℕ}
    (ha : Iterates step n a b) (hb : Iterates step m b c) : Iterates step (m+n) a c := by
  unfold Iterates at ha hb ⊢
  rw [Function.iterate_add_apply,ha]
  exact hb

theorem eval_scan_nil (seed : A) (i : K) (ws : Writes K A) (loop exit : L)
    (s : State K A) (he : s i = []) :
    TM2.stepAux (scan seed i ws loop exit) none s = atLabel exit s := by
  have hu : Function.update s i [] = s := by
    rw [← he,Function.update_eq_self]
  simp [scan,TM2.stepAux,advance,atLabel,he,hu]

theorem eval_scan_cons (seed a : A) (i : K) (ws : Writes K A) (loop exit : L)
    (s : State K A) (xs : List A) (he : s i = a :: xs) :
    TM2.stepAux (scan seed i ws loop exit) none s =
      atLabel loop (fun j => writePrefix ws a j ++ Function.update s i xs j) := by
  simp [scan,TM2.stepAux,advance,atLabel,he,eval_pushes]

/-- A scan costs one step per source element and one to take the exit. No write
may feed the source. Output writes are in reverse source order. -/
theorem scan_iterates (M : L → Stmt K A L) (seed : A) (i : K) (ws : Writes K A)
    (loop exit : L) (hM : M loop = scan seed i ws loop exit)
    (hkeys : ∀ p ∈ ws, p.1 ≠ i) (s : State K A) :
    Iterates (TM2.step M) ((s i).length+1) (atLabel loop s)
      (atLabel exit (nextStore i ws (s i) s)) := by
  generalize hx : s i = xs
  induction xs generalizing s with
  | nil =>
    have hs : nextStore i ws [] s = s := by
      funext j
      by_cases he : j = i
      · subst j
        simp [nextStore,hx]
      · simp [nextStore,he]
    have hstep : TM2.step M (atLabel loop s) = some (atLabel exit s) := by
      simp only [atLabel,TM2.step,hM]
      exact congrArg some (eval_scan_nil seed i ws loop exit s hx)
    rw [hs]
    exact hstep
  | cons a xs ih =>
    let t : State K A := fun j => writePrefix ws a j ++ Function.update s i xs j
    have ht : t i = xs := by
      simp [t,writePrefix_empty_of_absent hkeys]
    have he : nextStore i ws xs t = nextStore i ws (a :: xs) s := by
      funext j
      by_cases hj : j = i
      · simp [nextStore,hj]
      · simp [nextStore,hj,t,Function.update_of_ne hj,List.append_assoc]
    have hstep : TM2.step M (atLabel loop s) = some (atLabel loop t) := by
      simp only [atLabel,TM2.step,hM]
      exact congrArg some (eval_scan_cons seed a i ws loop exit s xs hx)
    simpa only [he,List.length_cons] using (ih t ht).prepend hstep

#print axioms scan_iterates

end Kernelization.StackScan

end

section -- KernelBudget


namespace Kernelization.StackScan

open Turing

inductive Slot
  | input | reverse | base | saved | left | right | scratch
  deriving DecidableEq

inductive Stage
  | again | copy | restore | normalize
  deriving DecidableEq

inductive BudgetLabel (d : ℕ)
  | init | read | restoreInput | round (r : Fin d) (stage : Stage) | finished
  deriving DecidableEq

variable {A : Type}

def store (input reverse base saved left right scratch : List A) : State Slot A
  | .input => input
  | .reverse => reverse
  | .base => base
  | .saved => saved
  | .left => left
  | .right => right
  | .scratch => scratch

def enter (d i : ℕ) : BudgetLabel d :=
  if hi : i < d then .round ⟨i,hi⟩ .again else .finished

def budget (seed : A) (d : ℕ) : BudgetLabel d → Stmt Slot A (BudgetLabel d)
  | .init => .push .base (fun _ => seed) (.push .left (fun _ => seed) (advance .read))
  | .read => scan seed .input [(.reverse, id),(.base, fun _ => seed)] .read .restoreInput
  | .restoreInput => scan seed .reverse [(.input, id),(.saved, id)] .restoreInput (enter d 0)
  | .round r .again =>
      .pop .left (fun _ x => x) (.branch Option.isSome
        (advance (.round r .copy)) (advance (.round r .normalize)))
  | .round r .copy => scan seed .base [(.scratch,id),(.right,id)]
      (.round r .copy) (.round r .restore)
  | .round r .restore => scan seed .scratch [(.base,id)]
      (.round r .restore) (.round r .again)
  | .round r .normalize => scan seed .right [(.left,id)]
      (.round r .normalize) (enter d (r.val + 1))
  | .finished => .halt

def initial (w : List A) : State Slot A := store w [] [] [] [] [] []
def prepared (seed : A) (w : List A) : State Slot A :=
  store w [] (List.replicate (w.length+1) seed) w [seed] [] []

theorem flatMap_single_output (f : A → A) (as : List A) :
    as.flatMap (fun a => [f a]) = as.map f := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [ih]

theorem budget_init (seed : A) (d : ℕ) (w : List A) :
    Iterates (TM2.step (budget seed d)) (2*w.length+3)
      (atLabel .init (initial w))
      (atLabel (enter d 0) (prepared seed w)) := by
  let mid := store w [] [seed] [] [seed] [] []
  let rev := store [] w.reverse (List.replicate (w.length+1) seed) [] [seed] [] []
  have h0 : TM2.step (budget seed d) (atLabel .init (initial w)) =
      some (atLabel .read mid) := by
    simp only [TM2.step,atLabel,budget,TM2.stepAux,advance]
    congr 3
    funext j
    cases j <;> rfl
  have e1 :
      nextStore .input [(.reverse,id),(.base,fun _ : A => seed)] w mid = rev := by
    funext j
    cases j <;> simp [nextStore,writePrefix,mid,rev,store,flatMap_single_output,List.map_const']
    simpa only [List.replicate_one] using
      (List.replicate_append_replicate (n:=w.length) (m:=1) (a:=seed))
  have e2 :
      nextStore .reverse [(.input,id),(.saved,id)] w.reverse rev = prepared seed w := by
    funext j
    cases j <;> simp [nextStore,writePrefix,rev,prepared,store,flatMap_single_output]
  have h1 := scan_iterates (budget seed d) seed .input
    [(.reverse,id),(.base,fun _ : A => seed)] .read .restoreInput rfl
    (by intro p h; simp at h; rcases h with rfl | rfl <;> simp) mid
  have h2 := scan_iterates (budget seed d) seed .reverse [(.input,id),(.saved,id)]
    .restoreInput (enter d 0) rfl
    (by intro p h; simp at h; rcases h with rfl | rfl <;> simp) rev
  change Iterates _ (w.length+1) _ (atLabel _ (nextStore _ _ w mid)) at h1
  change Iterates _ (w.reverse.length+1) _ (atLabel _ (nextStore _ _ w.reverse rev)) at h2
  rw [e1] at h1
  rw [e2,List.length_reverse] at h2
  have he := (h1.prepend h0).trans h2
  convert he using 1 <;> omega

#print axioms budget_init

end Kernelization.StackScan

end

section -- KernelBudgetMultiply


namespace Kernelization.StackScan

open Turing

variable {A : Type}

def workStore (seed : A) (w : List A) (base left right scratch : ℕ) : State Slot A :=
  store w [] (List.replicate base seed) w (List.replicate left seed)
    (List.replicate right seed) (List.replicate scratch seed)

theorem budget_copy_restore (seed : A) (d : ℕ) (r : Fin d) (w : List A) (n left right : ℕ) :
    Iterates (TM2.step (budget seed d)) ((n+1)+(n+1))
      (atLabel (.round r .copy) (workStore seed w n left right 0))
      (atLabel (.round r .again) (workStore seed w n left (n+right) 0)) := by
  let s := workStore seed w n left right 0
  let t := workStore seed w 0 left (n+right) n
  have e1 : nextStore .base [(.scratch,id),(.right,id)] (s .base) s = t := by
    funext j
    cases j <;> simp [nextStore,writePrefix,s,t,store,workStore,flatMap_single_output]
  have e2 : nextStore .scratch [(.base,id)] (t .scratch) t =
      workStore seed w n left (n+right) 0 := by
    funext j
    cases j <;> simp [nextStore,writePrefix,t,store,workStore,flatMap_single_output]
  have h1 := scan_iterates (budget seed d) seed .base [(.scratch,id),(.right,id)]
    (.round r .copy) (.round r .restore) rfl
    (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> simp) s
  have h2 := scan_iterates (budget seed d) seed .scratch [(.base,id)]
    (.round r .restore) (.round r .again) rfl
    (by intro p hp; simp at hp; subst p; simp) t
  rw [e1] at h1
  rw [e2] at h2
  simpa [s,t,workStore,store] using h1.trans h2

theorem budget_accumulate (seed : A) (d : ℕ) (r : Fin d) (w : List A) (n left right : ℕ) :
    Iterates (TM2.step (budget seed d)) (left*(2*n+3)+1)
      (atLabel (.round r .again) (workStore seed w n left right 0))
      (atLabel (.round r .normalize) (workStore seed w n 0 (left*n+right) 0)) := by
  induction left generalizing right with
  | zero =>
    have ht : Function.update (workStore seed w n 0 right 0) .left [] =
        workStore seed w n 0 right 0 := by
      funext j
      cases j <;> rfl
    have hstep : TM2.step (budget seed d)
        (atLabel (.round r .again) (workStore seed w n 0 right 0)) =
        some (atLabel (.round r .normalize) (workStore seed w n 0 right 0)) := by
      simp only [TM2.step,atLabel,budget,TM2.stepAux]
      rw [show workStore seed w n 0 right 0 .left = [] from rfl]
      simp [TM2.stepAux,advance,ht]
    have hzero : Iterates (TM2.step (budget seed d)) 0 
        (atLabel (.round r .normalize) (workStore seed w n 0 right 0))
        (atLabel (.round r .normalize) (workStore seed w n 0 right 0)) := rfl
    simpa only [Nat.zero_mul,Nat.zero_add] using hzero.prepend hstep
  | succ m ih =>
    have eu : Function.update (workStore seed w n (m+1) right 0) .left (List.replicate m seed) =
        workStore seed w n m right 0 := by
      funext j
      cases j <;> rfl
    have hstep : TM2.step (budget seed d)
        (atLabel (.round r .again) (workStore seed w n (m+1) right 0)) =
        some (atLabel (.round r .copy) (workStore seed w n m right 0)) := by
      have hn : workStore seed w n (m+1) right 0 .left = seed :: List.replicate m seed := by
        exact List.replicate_succ
      simp [TM2.step,budget,atLabel,TM2.stepAux,advance,hn,eu]
    have hcopy := budget_copy_restore seed d r w n m right
    have hmore := ((hcopy.prepend hstep).trans (ih (n+right)))
    have he : m*n+(n+right) = (m+1)*n+right := by ring
    rw [he] at hmore
    have ht : m*(2*n+3)+1+((n+1+(n+1))+1) = (m+1)*(2*n+3)+1 := by ring
    rwa [ht] at hmore

theorem budget_round (seed : A) (d : ℕ) (r : Fin d) (w : List A) (n m : ℕ) :
    Iterates (TM2.step (budget seed d)) (m*(3*n+3)+2)
      (atLabel (.round r .again) (workStore seed w n m 0 0))
      (atLabel (enter d (r.val+1)) (workStore seed w n (m*n) 0 0)) := by
  have acc := budget_accumulate seed d r w n m 0
  simp only [Nat.add_zero] at acc
  let s := workStore seed w n 0 (m*n) 0
  have e : nextStore .right [(.left,id)] (s .right) s = workStore seed w n (m*n) 0 0 := by
    funext j
    cases j <;> simp [nextStore,writePrefix,s,store,workStore,flatMap_single_output]
  have h := scan_iterates (budget seed d) seed .right [(.left,id)]
    (.round r .normalize) (enter d (r.val+1)) rfl
    (by intro p hp; simp at hp; subst p; simp) s
  rw [e] at h
  have hlen : (s .right).length = m*n := List.length_replicate
  rw [hlen] at h
  have eqcost : (m*n+1)+(m*(2*n+3)+1) = m*(3*n+3)+2 := by ring
  simpa only [eqcost] using acc.trans h

def roundsCost (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => n^i*(3*n+3)+2+roundsCost n i

theorem budget_rounds (seed : A) (d : ℕ) (w : List A) (n i : ℕ) (hi : i ≤ d) :
    Iterates (TM2.step (budget seed d)) (roundsCost n i)
      (atLabel (enter d 0) (workStore seed w n 1 0 0))
      (atLabel (enter d i) (workStore seed w n (n^i) 0 0)) := by
  induction i with
  | zero => simp [roundsCost,Iterates]
  | succ i ih =>
    have hlt : i < d := Nat.lt_of_succ_le hi
    have h := budget_round seed d ⟨i,hlt⟩ w n (n^i)
    have he : enter d i = .round ⟨i,hlt⟩ .again := dif_pos hlt
    have hinit := ih (Nat.le_of_succ_le hi)
    rw [he] at hinit
    simpa only [roundsCost,pow_succ] using hinit.trans h

theorem roundsCost_le (n d : ℕ) (hn : 1 ≤ n) : roundsCost n d ≤ (8*d)*n^(d+1) := by
  induction d with
  | zero => simp [roundsCost]
  | succ d ih =>
    have hx : 1 ≤ n^(d+1) := Nat.one_le_pow _ _ (by omega)
    have hmul : n^d*(3*n+3) ≤ n^d*(6*n) :=
      Nat.mul_le_mul_left _ (by omega)
    have hmul' : n^d*(3*n+3) ≤ 6*n^(d+1) := by
      calc
        _ ≤ n^d*(6*n) := hmul
        _ = _ := by rw [pow_succ]; ring
    have hstep : n^d*(3*n+3)+2 ≤ 8*n^(d+1) := by omega
    have hpow : n^(d+1) ≤ n^(d+1+1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    calc
      roundsCost n (d+1) ≤ 8*n^(d+1)+(8*d)*n^(d+1) := Nat.add_le_add hstep ih
      _ = (8*(d+1))*n^(d+1) := by ring
      _ ≤ (8*(d+1))*n^(d+1+1) := Nat.mul_le_mul_left _ hpow

/-- A fixed-exponent budget is built by a finite program in the charged model.
It restores the input, keeps a second copy and leaves the exact unary power. -/
theorem polynomial_budget (seed : A) (d : ℕ) (w : List A) :
    ∃ steps ≤ (8*d+3)*(w.length+1)^(d+1),
      Iterates (TM2.step (budget seed d)) steps
        (atLabel .init (initial w))
        (atLabel .finished (workStore seed w (w.length+1) ((w.length+1)^d) 0 0)) := by
  have hn : 1 ≤ w.length+1 := by omega
  have hi := budget_init seed d w
  have hr := budget_rounds seed d w (w.length+1) d le_rfl
  have he : enter d d = .finished := dif_neg (Nat.lt_irrefl d)
  rw [he] at hr
  have ep : prepared seed w = workStore seed w (w.length+1) 1 0 0 := rfl
  rw [ep] at hi
  refine ⟨_,?_,hi.trans hr⟩
  have hpow : (w.length+1) ≤ (w.length+1)^(d+1) := by
    simpa only [pow_one] using (Nat.pow_le_pow_right hn (show 1 ≤ d+1 by omega))
  have hinit : 2*w.length+3 ≤ 3*(w.length+1)^(d+1) := by omega
  calc
    _ ≤ (8*d)*(w.length+1)^(d+1)+3*(w.length+1)^(d+1) :=
      Nat.add_le_add (roundsCost_le _ _ hn) hinit
    _ = _ := by ring

#print axioms polynomial_budget

end Kernelization.StackScan

end

section -- KernelBudgetInterface


namespace Kernelization.StackScan

open Turing

instance slotFintype : Fintype Slot :=
  Fintype.ofList [.input,.reverse,.base,.saved,.left,.right,.scratch]
    (by intro x; cases x <;> simp)

instance labelFintype (d : ℕ) : Fintype (BudgetLabel d) :=
  Fintype.ofList ([.init,.read,.restoreInput,.finished] ++
    (List.finRange d).flatMap
      (fun r => [.round r .again,.round r .copy,.round r .restore,.round r .normalize]))
    (by
      intro x
      cases x with
      | round r stage =>
        apply List.mem_append_right
        exact List.mem_flatMap.mpr ⟨r,List.mem_finRange r,by cases stage <;> simp⟩
      | init | read | restoreInput | finished => simp)

theorem polynomial_unary_budget_checked {A : Type} (seed : A) (d : ℕ) :
    ∃ (K L : Type) (eqK : DecidableEq K) (_ : Fintype K) (_ : Fintype L)
      (program : L → TM2.Stmt (fun _ : K => A) L (Option A))
      (start done : L) (input backup fuel : K),
      letI : DecidableEq K := eqK
      start ≠ done ∧ input ≠ backup ∧ input ≠ fuel ∧ backup ≠ fuel ∧
      ∀ w : List A, ∃ (steps : ℕ) (out : K → List A),
        steps ≤ (8*d+3)*(w.length+1)^(d+1) ∧
        (flip Option.bind (TM2.step program))^[steps]
          (some ⟨some start, none, fun k => if k = input then w else []⟩) =
          some ⟨some done, none, out⟩ ∧
        out input = w ∧ out backup = w ∧ out fuel = List.replicate ((w.length+1)^d) seed := by
  refine ⟨Slot, BudgetLabel d, inferInstance, inferInstance, inferInstance,
    budget seed d, .init, .finished, .input, .saved, .left,
    by simp, by simp, by simp, by simp, ?_⟩
  intro w
  obtain ⟨steps,ht,h⟩ := polynomial_budget seed d w
  have startStacks : (fun k : Slot => if k = .input then w else []) = initial w := by
    funext k
    cases k <;> rfl
  refine ⟨steps, workStore seed w (w.length+1) ((w.length+1)^d) 0 0, ht, ?_, rfl, rfl, rfl⟩
  rw [startStacks]
  exact h

#print axioms polynomial_unary_budget_checked

end Kernelization.StackScan

end

namespace Kernelization

open Turing

theorem _root_.solution {A : Type} (seed : A) (d : ℕ) :
    ∃ (K L : Type) (eqK : DecidableEq K) (_ : Fintype K) (_ : Fintype L)
      (program : L → TM2.Stmt (fun _ : K => A) L (Option A))
      (start done : L) (input backup fuel : K),
      letI : DecidableEq K := eqK
      start ≠ done ∧ input ≠ backup ∧ input ≠ fuel ∧ backup ≠ fuel ∧
      ∀ w : List A, ∃ (steps : ℕ) (out : K → List A),
        steps ≤ (8*d+3)*(w.length+1)^(d+1) ∧
        (flip Option.bind (TM2.step program))^[steps]
          (some ⟨some start, none, fun k => if k = input then w else []⟩) =
          some ⟨some done, none, out⟩ ∧
        out input = w ∧ out backup = w ∧ out fuel = List.replicate ((w.length+1)^d) seed := StackScan.polynomial_unary_budget_checked seed d

end Kernelization
