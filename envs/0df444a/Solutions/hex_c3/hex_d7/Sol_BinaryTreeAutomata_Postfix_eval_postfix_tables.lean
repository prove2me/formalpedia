-- Prove2me | solution 1 for BinaryTreeAutomata.Postfix.eval_postfix_tables
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-28T06:32:51.336095+00:00
-- url     : https://prove2.me/submissions/6191210f-a434-42ca-86a9-c4118b733b49

import Mathlib
import Definitions.hex_b3.hex_b4.Def_BinaryTreeAutomata_PostfixTables
import Definitions.hex_08.hex_69.Def_HMBinPacking_OutputsWithin

namespace BinaryTreeAutomata
open TableTree

namespace Postfix

private inductive Mode | scan | leafValue | findRow | skipRow | findCell | skipCell | copyCell | rest
  deriving DecidableEq

private instance : Fintype Mode := Fintype.ofList [.scan,.leafValue,.findRow,.skipRow,.findCell,.skipCell,.copyCell,.rest]
  (by intro x; cases x <;> simp)

private inductive Action where
  | keep (next : Mode)
  | push (bit : Bool) (next : Mode)
  | select (keepZero : Bool) (hit skip : Mode)

private def instruction : Mode → Token → Action
  | .scan, .leaf => .push false .leafValue
  | .scan, .branch => .keep .findRow
  | .leafValue, .mark => .push true .leafValue
  | .leafValue, .blockEnd => .keep .scan
  | .findRow, .row => .select false .findCell .skipRow
  | .skipRow, .rowEnd => .keep .findRow
  | .findCell, .cell => .select true .copyCell .skipCell
  | .skipCell, .cellEnd => .keep .findCell
  | .copyCell, .mark => .push true .copyCell
  | .copyCell, .cellEnd => .keep .rest
  | .rest, .blockEnd => .keep .scan
  | m, _ => .keep m

private abbrev Stack := List Bool
private def Action.exec : Action → Stack → Mode × Stack
  | .keep m, s => (m,s)
  | .push b m, s => (m,b::s)
  | .select keepZero hit skip, s =>
    if s.headD false then (skip,s.tail)
    else (hit, if keepZero then false :: s.tail else s.tail)

private def step (c : Mode × Stack) (t : Token) : Mode × Stack :=
  (instruction c.1 t).exec c.2

private def run (xs : List Token) (m : Mode) (s : Stack) : Mode × Stack :=
  xs.foldl step (m,s)

private lemma run_append {a b : List Token} {m n : Mode} {v w : Stack}
    (h : run a m v = (n,w)) : run (a ++ b) m v = run b n w := by
  unfold run at *
  rw [List.foldl_append,h]

private lemma run_ignores (xs : List Token) (m : Mode) (s : Stack)
    (h : ∀ t ∈ xs, instruction m t = .keep m) : run xs m s = (m,s) := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    have ht := h t (by simp)
    simpa [run, step, ht, Action.exec] using ih (fun a ha => h a (by simp [ha]))

private lemma run_marks (n : ℕ) (m : Mode) (s : Stack)
    (h : instruction m .mark = .push true m) :
    run (List.replicate n .mark) m s = (m,List.replicate n true ++ s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change run (List.replicate n .mark) ((instruction m .mark).exec s).1
      ((instruction m .mark).exec s).2 = _
    rw [h]
    change run _ m (true :: s) = _
    rw [ih, List.replicate_succ']
    simp

private lemma skip_cell_payload {m : Mode}
    (hm : m = .skipRow ∨ m = .rest) (q : ℕ) (s : Stack) :
    run (cellTokens q) m s = (m,s) := by
  apply run_ignores
  intro t ht
  rcases hm with rfl | rfl <;> cases t <;> simp_all [cellTokens, instruction]

private lemma skip_cells {m : Mode}
    (hm : m = .skipRow ∨ m = .rest) (r : List ℕ) (s : Stack) :
    run (r.flatMap cellTokens) m s = (m,s) := by
  induction r with
  | nil => rfl
  | cons q r ih =>
    rw [List.flatMap_cons, run_append (skip_cell_payload hm q s), ih]

private lemma skip_suffix_rows (tab : List (List ℕ)) (s : Stack) :
    run (tab.flatMap rowTokens) .rest s = (.rest,s) := by
  induction tab with
  | nil => rfl
  | cons row tab ih =>
    have hr : run (rowTokens row) .rest s = (.rest,s) := by
      change run (row.flatMap cellTokens ++ [.rowEnd]) .rest s = _
      rw [run_append (skip_cells (Or.inr rfl) row s)]
      rfl
    rw [List.flatMap_cons,run_append hr,ih]

private lemma find_cell (r : List ℕ) {i q : ℕ} (hq : r[i]? = some q) (s : Stack) :
    run (r.flatMap cellTokens) .findCell (stateWord i ++ s) = (.rest,stateWord q ++ s) := by
  induction r generalizing i with
  | nil => simp at hq
  | cons a r ih =>
    cases i with
    | zero =>
      have ha : a = q := by simpa using hq
      subst q
      have first : run (cellTokens a) .findCell (stateWord 0 ++ s) = (.rest,stateWord a ++ s) := by
        change run (List.replicate a .mark ++ [.cellEnd]) .copyCell (false::s) = _
        rw [run_append (run_marks a .copyCell (false::s) rfl)]
        simp [run,step,instruction,Action.exec,stateWord,List.append_assoc]
      rw [List.flatMap_cons,run_append first,skip_cells (Or.inr rfl)]
    | succ i =>
      have first : run (cellTokens a) .findCell (stateWord (i+1) ++ s) = (.findCell,stateWord i ++ s) := by
        have old : stateWord (i+1) ++ s = true :: (stateWord i ++ s) := by
          simp [stateWord,List.replicate_succ]
        rw [old]
        change run (List.replicate a .mark ++ [.cellEnd]) .skipCell (stateWord i ++ s) = _
        have skip : run (List.replicate a .mark) .skipCell (stateWord i ++ s) =
            (.skipCell,stateWord i ++ s) := by
          apply run_ignores
          intro t ht
          have he := List.eq_of_mem_replicate ht
          subst t
          rfl
        rw [run_append skip]
        rfl
      rw [List.flatMap_cons,run_append first,ih (by simpa using hq)]

private lemma find_row (tab : List (List ℕ)) {i j q : ℕ} {row : List ℕ}
    (hr : tab[j]? = some row) (hq : row[i]? = some q) (s : Stack) :
    run (tab.flatMap rowTokens) .findRow (stateWord j ++ (stateWord i ++ s)) =
      (.rest,stateWord q ++ s) := by
  induction tab generalizing j with
  | nil => simp at hr
  | cons a tab ih =>
    cases j with
    | zero =>
      have ha : a = row := by simpa using hr
      subst a
      have first : run (rowTokens row) .findRow (stateWord 0 ++ (stateWord i ++ s)) =
          (.rest,stateWord q ++ s) := by
        change run (row.flatMap cellTokens ++ [.rowEnd]) .findCell (stateWord i ++ s) = _
        rw [run_append (find_cell row hq s)]
        rfl
      rw [List.flatMap_cons,run_append first,skip_suffix_rows]
    | succ j =>
      have first : run (rowTokens a) .findRow (stateWord (j+1) ++ (stateWord i ++ s)) =
          (.findRow,stateWord j ++ (stateWord i ++ s)) := by
        have old : stateWord (j+1) = true :: stateWord j := by simp [stateWord,List.replicate_succ]
        rw [old]
        change run (a.flatMap cellTokens ++ [.rowEnd]) .skipRow (stateWord j ++ (stateWord i ++ s)) = _
        rw [run_append (skip_cells (Or.inl rfl) a _)]
        rfl
      rw [List.flatMap_cons,run_append first,ih (by simpa using hr)]

private theorem run_tree {t : TableTree} {q : ℕ} (h : t.Evaluates q) (s : Stack) :
    run t.tokens .scan s = (.scan,stateWord q ++ s) := by
  induction h generalizing s with
  | leaf q =>
    change run (List.replicate q .mark ++ [.blockEnd]) .leafValue (false::s) = _
    rw [run_append (run_marks q .leafValue (false::s) rfl)]
    simp [run,step,instruction,Action.exec,stateWord,List.append_assoc]
  | @branch l r i j q row tab _ _ hr hq il ir =>
    rw [TableTree.tokens, List.append_assoc, run_append (il s), run_append (ir _)]
    change run (tab.flatMap rowTokens ++ [.blockEnd]) .findRow (stateWord j ++ (stateWord i ++ s)) = _
    rw [run_append (find_row tab hr hq s)]
    rfl

open Turing

private abbrev Register := Option Bool
private abbrev Stmt := TM2.Stmt (fun _ : Bool => Bool) Mode Register

private def jump (m : Mode) : Stmt := .load (fun _ => none) (.goto (fun _ => m))

private def nativeAction : Action → Stmt
  | .keep m => jump m
  | .push b m => .push true (fun _ => b) (jump m)
  | .select keepZero hit skip =>
    .pop true (fun _ b => b) (.branch (fun b => b.getD false)
      (jump skip) (if keepZero then .push true (fun _ => false) (jump hit) else jump hit))

private def readBit (lo hi : Stmt) : Stmt :=
  .pop false (fun _ b => b) (.branch (fun b => b.getD false) hi lo)

private def program (m : Mode) : Stmt :=
  let go := fun t => nativeAction (instruction m t)
  .pop false (fun _ b => b) (.branch Option.isSome
    (.branch (fun b => b.getD false)
      (readBit (readBit (go .rowEnd) (go .blockEnd)) (readBit (go .row) (go .cell)))
      (readBit (readBit (go .leaf) (go .branch)) (readBit (go .mark) (go .cellEnd))))
    .halt)

private def machine : TM2ComputableAux Bool Bool where
  tm := { k₀ := false, k₁ := true, Γ := fun _ => Bool, Λ := Mode, main := .scan,
          σ := Register, initialState := none, m := program }
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _

private def tapeData (input work : Stack) : Bool → List Bool
  | false => input
  | true => work

@[simp] private theorem readInput (i w : Stack) : tapeData i w false = i := rfl
@[simp] private theorem readWork (i w : Stack) : tapeData i w true = w := rfl

@[simp] private theorem onInput (input work new : Stack) :
    Function.update (tapeData input work) false new = tapeData new work := by
  funext b; cases b <;> rfl

@[simp] private theorem onWork (input work new : Stack) :
    Function.update (tapeData input work) true new = tapeData input new := by
  funext b; cases b <;> rfl

private def cfg (m : Option Mode) (input work : Stack) : machine.tm.Cfg :=
  ⟨m,none,tapeData input work⟩

private def next (o : Option machine.tm.Cfg) := o.bind machine.tm.step

private theorem nativeAction_step (a : Action) (reg : Register) (input work : Stack) :
    TM2.stepAux (nativeAction a) reg (tapeData input work) =
      cfg (some (a.exec work).1) input (a.exec work).2 := by
  cases a with
  | keep => rfl
  | push b m => simp [nativeAction,Action.exec,jump,TM2.stepAux,cfg] <;> rfl
  | select keepZero hit skip =>
    cases keepZero <;> cases work with
    | nil => simp [nativeAction,Action.exec,jump,TM2.stepAux,cfg] <;> rfl
    | cons b bs => cases b <;> simp [nativeAction,Action.exec,jump,TM2.stepAux,cfg] <;> rfl

private theorem step_token (m : Mode) (t : Token) (input w : Stack) :
    next (some (cfg (some m) (t.bits ++ input) w)) =
      some (cfg (some (step (m,w) t).1) input (step (m,w) t).2) := by
  change some (TM2.stepAux (program m) none (tapeData (t.bits ++ input) w)) = _
  cases t <;> simp [program,readBit,Token.bits,TM2.stepAux,step,nativeAction_step] <;> rfl

private theorem finish (s : Stack) :
    next (some (cfg (some .scan) [] s)) = some (cfg none [] s) := by
  change some (TM2.stepAux (program .scan) none (tapeData [] s)) = _
  simp [program,TM2.stepAux,cfg] <;> rfl

private lemma run_native (xs : List Token) (m : Mode) (w suffix : Stack) :
    next^[xs.length] (some (cfg (some m) (xs.flatMap Token.bits ++ suffix) w)) =
      some (cfg (some (run xs m w).1) suffix (run xs m w).2) := by
  induction xs generalizing m w with
  | nil => rfl
  | cons t xs ih =>
    rw [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons, List.append_assoc, step_token, ih]
    rfl

private lemma initial (input : Stack) : initList machine.tm input = cfg (some .scan) input [] := by
  unfold initList cfg
  congr 1
  funext b; cases b <;> rfl

private lemma finalCfg (out : Stack) : haltList machine.tm out = cfg none [] out := by
  unfold haltList cfg
  congr 1
  funext b; cases b <;> rfl

/-- The same machine evaluates every finite transition table. All of its stack alphabets are
Boolean. Its only nonempty final stack contains the unary representation of the root state. -/
theorem certified_eval_postfix_tables :
    ∃ M : Turing.TM2ComputableAux Bool Bool, (∀ i, Finite (M.tm.Γ i)) ∧
      ∀ (t : TableTree) (q : ℕ), t.Evaluates q →
        HMBinPacking.OutputsWithin M t.encode (stateWord q) (t.tokens.length + 1) := by
  refine ⟨machine, (fun _ => inferInstanceAs (Finite Bool)), ?_⟩
  intro t q h
  have st := run_native t.tokens .scan [] []
  rw [run_tree h []] at st
  simp only [List.append_nil] at st
  refine ⟨⟨⟨t.tokens.length+1,?_⟩,le_rfl⟩⟩
  have hi : initList machine.tm (t.encode.map machine.inputAlphabet.symm) = cfg (some .scan) t.encode [] :=
    (congrArg (fun v : Stack => initList machine.tm v) (List.map_id t.encode)).trans (initial _)
  have ho : haltList machine.tm ((stateWord q).map machine.outputAlphabet.symm) = cfg none [] (stateWord q) :=
    (congrArg (fun v : Stack => haltList machine.tm v) (List.map_id (stateWord q))).trans (finalCfg _)
  change next^[t.tokens.length+1] (some (initList machine.tm _)) = some (haltList machine.tm _)
  rw [hi,ho,Function.iterate_succ_apply',TableTree.encode,st,finish]

end Postfix
end BinaryTreeAutomata

open BinaryTreeAutomata.Postfix
open BinaryTreeAutomata BinaryTreeAutomata.TableTree

theorem solution :
    ∃ M : Turing.TM2ComputableAux Bool Bool, (∀ i, Finite (M.tm.Γ i)) ∧
      ∀ (t : TableTree) (q : ℕ), t.Evaluates q →
        HMBinPacking.OutputsWithin M t.encode (stateWord q) (t.tokens.length + 1) := by
  apply BinaryTreeAutomata.Postfix.certified_eval_postfix_tables <;> assumption
