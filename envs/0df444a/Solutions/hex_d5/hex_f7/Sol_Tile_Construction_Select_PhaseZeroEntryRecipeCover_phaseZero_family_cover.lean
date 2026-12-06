-- Prove2me | solution 1 for Tile.Construction.Select.PhaseZeroEntryRecipeCover.phaseZero_family_cover
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:21:26.640338+00:00
-- url     : https://prove2.me/submissions/92880d7a-9577-4af4-a2d8-09fcda5d8f5d

import Definitions.hex_91.hex_1e.Def_Tile_Construction_Passes_Cbp_MaterialStep_grp
import Definitions.hex_0b.hex_6e.Def_Tile_Construction_Tower_Ancestry_grp
import Definitions.hex_45.hex_5f.Def_Tile_Construction_Select_ReadCover_grp
import Theorems.hex_13.hex_2d.Thm_Tile_Construction_Tower_Outputs_return_take_prior
import Theorems.hex_3c.hex_77.Thm_Tile_Construction_Transport_SenderPrime_inv_all
import Definitions.hex_a5.hex_b5.Def_Tile_Construction_Invariant_CleanRoot_grp
import Definitions.hex_c1.hex_f8.Def_Tile_Construction_Tower_BlockedOccupied

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Prefix.ReaderWord
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderWord

open Tile.Construction.Prefix.Q6serGen

theorem qrun_append (s : QState) (u v : List Bool) :
    qrun s (u ++ v) = ((qrun s u).1 ++ (qrun (qrun s u).2 v).1, (qrun (qrun s u).2 v).2) := by
  induction u generalizing s with
  | nil => rfl
  | cons b u ih =>
      simp only [List.cons_append, qrun, ih, List.cons_append]

/-- In counter `i`, one digit pair `(β, α)` is written `(β, β)`. -/
theorem pair_table : ∀ i, i < 16 → 1 ≤ i → ∀ β α : Bool,
    qrun (qB i) (bitSym β ++ bitSym α) = (bitSym β ++ bitSym β, qB i) := by
  decide +kernel

theorem pair_step (i : Nat) (hi : 1 ≤ i) (hi' : i ≤ 15) (β α : Bool) :
    qrun (qB i) (bitSym β ++ bitSym α) = (bitSym β ++ bitSym β, qB i) :=
  pair_table i (by omega) hi β α

/-- A separator after counter `i < 15` is copied unmarked and opens counter `i + 1`. -/
theorem sep_table : ∀ i, i < 15 → 1 ≤ i → ∀ m : Bool,
    qrun (qB i) (sepSym m) = (sepSym false, qB (i + 1)) := by
  decide +kernel

theorem sep_step (i : Nat) (hi : 1 ≤ i) (hi' : i < 15) (m : Bool) :
    qrun (qB i) (sepSym m) = (sepSym false, qB (i + 1)) :=
  sep_table i hi' hi m

/-- The first separator (read in the `MARK` state) is copied unmarked. -/
theorem mark_step : ∀ m : Bool, qrun qMark (sepSym m) = (sepSym false, qB 1) := by
  decide +kernel

/-- The unmarked separator after counter `15` closes the block. -/
theorem last_step : qrun (qB 15) (sepSym false) = (sepSym false, qBody) := by
  decide +kernel

/-- **One counter is restored**: from the state of counter `i`, any list of
digit pairs is written with every working digit equal to its pristine digit,
and the driver stays in counter `i`. -/
theorem counter_restore (i : Nat) (hi : 1 ≤ i) (hi' : i ≤ 15) :
    ∀ c : List (Bool × Bool), qrun (qB i) (pairsIn c) = (pairsOut c, qB i) := by
  intro c
  induction c with
  | nil => rfl
  | cons p c ih =>
      have hin : pairsIn (p :: c) = (bitSym p.1 ++ bitSym p.2) ++ pairsIn c := by
        simp [pairsIn]
      have hout : pairsOut (p :: c) = (bitSym p.1 ++ bitSym p.1) ++ pairsOut c := by
        simp [pairsOut]
      rw [hin, hout, qrun_append, pair_step i hi hi' p.1 p.2]
      simp only [ih]

/-- Counters `i+1 .. i+k` (each a marked or unmarked separator and a counter),
read from the state of counter `i`, are written restored and unmarked. -/
theorem fields_restore :
    ∀ (fs : List (Bool × List (Bool × Bool))) (i : Nat), 1 ≤ i → i + fs.length ≤ 15 →
      qrun (qB i) (fieldsIn fs) = (fieldsOut fs, qB (i + fs.length)) := by
  intro fs
  induction fs with
  | nil => intro i _ _; rfl
  | cons f fs ih =>
      intro i hi hlen
      simp only [List.length_cons] at hlen
      have hin : fieldsIn (f :: fs) = sepSym f.1 ++ (pairsIn f.2 ++ fieldsIn fs) := by
        simp [fieldsIn]
      have hout : fieldsOut (f :: fs) = sepSym false ++ (pairsOut f.2 ++ fieldsOut fs) := by
        simp [fieldsOut]
      rw [hin, hout, qrun_append, sep_step i hi (by omega) f.1]
      simp only
      rw [qrun_append, counter_restore (i + 1) (by omega) (by omega) f.2]
      simp only
      rw [ih (i + 1) (by omega) (by omega)]
      simp only [List.length_cons]
      refine Prod.ext rfl ?_
      simp only
      congr 1
      omega

/-- **The counter block is restored (`a := b`, marks cleared).**  For every
first counter `c₁` with separator mark `m`, and every fourteen further counters
`fs` (each with its own separator mark), the Q6SER driver entering the block in
the `MARK` state writes the block with every separator unmarked and every
working digit equal to its pristine digit, and leaves it in the `BODY` state.
Widths and digits are arbitrary. -/
theorem counterBlock_restore (m : Bool) (c : List (Bool × Bool))
    (fs : List (Bool × List (Bool × Bool))) (hfs : fs.length = 14) :
    qrun qMark (sepSym m ++ pairsIn c ++ fieldsIn fs ++ sepSym false) =
      (sepSym false ++ pairsOut c ++ fieldsOut fs ++ sepSym false, qBody) := by
  rw [qrun_append, qrun_append, qrun_append, mark_step m]
  simp only
  rw [counter_restore 1 le_rfl (by omega) c]
  simp only
  rw [fields_restore fs 1 le_rfl (by omega), hfs]
  simp only
  rw [last_step]

end Tile.Construction.Prefix.ReaderWord



end

-- source: Tile.Construction.Prefix.SourceStateClass
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationTemplateAgreement

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.Transition

theorem symbolStep_written (words : Finset Word) (options : List Word)
    (p : Prefix words) (b : Bool) (output : Word → Word)
    (cont : Prefix words → State) (finish : Word → State) :
    (symbolStep words options p b output cont finish).1 =
      match (options.filter fun w => p.1 ++ [b] <+: w).head? with
      | none => b
      | some w => (output w).getD p.1.length b := by
  unfold symbolStep
  cases h : (options.filter fun w => p.1 ++ [b] <+: w).head? with
  | none => simp [h]
  | some w => simp [h]; split_ifs <;> rfl

theorem step_body_written (p : Prefix bodyWords) (b : Bool) :
    (step (.body p) b).1 =
      match (bodyOptions.filter fun w => p.1 ++ [b] <+: w).head? with
      | none => b
      | some w => (bodyOutput w).getD p.1.length b := by
  exact symbolStep_written bodyWords bodyOptions p b bodyOutput State.body
    (fun w => if w == separatorWord false then .probe emptyProbe else .body emptyBody)

theorem step_written_eq (s : State) (b : Bool) :
    (step s b).1 = sourceWritten s b := by
  cases s with
  | head => cases b <;> rfl
  | bad => cases b <;> rfl
  | done => cases b <;> rfl
  | d0 p => exact symbolStep_written directionWords directionOptions p b id _ _
  | d1 p => exact symbolStep_written directionWords directionOptions p b id _ _
  | mark p => exact (symbolStep_written separatorWords separatorOptions p b
      (fun _ => separatorWord false) _ _)
  | a i saved p => exact (symbolStep_written bitWords bitOptions p b
      (fun _ => bitWord saved) _ _)
  | b i p => exact (symbolStep_written (counterWords i) (counterOptions i) p b
      (fun w => if isBit w then w else separatorWord false) _ _)
  | body p => exact step_body_written p b
  | probe p => exact (symbolStep_written bitOrZeroSeparator
      bitOrZeroSeparatorOptions p b id _ _)
  | ending p => exact symbolStep_written endWords [endWord] p b id _ _

theorem sourceState_writtenBit (q : QState) (b : Bool) :
    (step (sourceState q) b).1 = (qdelta q b).1 := by
  rw [step_written_eq]
  cases q <;> cases b <;> decide +kernel

end Tile.Construction.Prefix.StationTemplateAgreement



end

-- source: Tile.Construction.Passes.Out.CarriedWord
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

section Scan

variable {σ : Type} (f : σ → Sym → Sym × σ)

end Scan

theorem pfx_cb (ss : Option ℕ) : ∀ (i : ℕ) (cb : List (List (Bool × Bool))),
    (cbSyms ss i cb).map pfxSym = cbSyms none i (cb.map (List.map fun x => (x.1, x.1)))
  | _, [] => rfl
  | i, c :: cs => by
      simp [cbSyms, pfx_cb ss (i + 1) cs, pfxSym, Function.comp_def]

theorem pfx_flags (L : Bool) (em t : Option ℕ) : ∀ (i : ℕ) (ms : List Mark),
    (flagSyms L em t i ms).map pfxSym = flagSyms L none none i ms
  | _, [] => rfl
  | i, m :: ms => by simp [flagSyms, pfx_flags L em t (i + 1) ms, pfxSym]

theorem pfx_recs (c : Content) (mk : Marks) : ∀ (k r : ℕ),
    (recsFrom c mk r k).map pfxSym = recsFrom c.restore (pfxMarks mk) r k
  | 0, _ => rfl
  | k + 1, r => by
      simp only [recsFrom, List.map_append, List.map_cons, recSyms, segsOf, segSyms, pfx_flags,
        pfxSym, pfx_recs c mk k (r + 1)]
      rfl

/-- **PFX** (ROUND3 6.3 (a)): the working row is the delivered word with
`a := b` in every counter and every mark except `LIVE` cleared. -/
theorem pfx_pass (c : Content) (mk : Marks) :
    pfxPass (render c mk) = render c.restore (pfxMarks mk) := by
  simp [pfxPass, render, preSyms, postSyms, pfx_cb, pfx_recs, pfxSym, pfxMarks,
    Content.restore, Function.comp_def]

section ScanO

variable {σ : Type} (f : σ → Sym → Option (Sym × σ))

end ScanO

end Tile.Construction.Passes.Out.CarriedWord



end

-- source: Tile.Construction.Native.SelectClassifier
section

set_option autoImplicit false

namespace Tile.Construction.Native.SelectClassifier

open Tile.ATAM

open Tile.Construction.Select.Select

/-- The even source shape retains the original choice kind at index eight. -/
theorem even_commit_getElem (d : Fin 4) (bp : Bool) :
    ((Tile.Construction.Family.Select.evenData d).slots false bp)[8]? =
      some ((pos 0 (-1) 0, commitKind d false bp, Mode.choice) : Slot) := by
  fin_cases d <;> cases bp <;> rfl

end Tile.Construction.Native.SelectClassifier



end

-- source: Tile.Construction.Prefix.StationHandoffTransition
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationHandoffTransition

open Q6serGen Tile.Construction.Prefix.Transition

/-- The typed source adapter commutes with the next-state component of the
numeric generator. The kernel checks each finite control branch once, over the constructor
indices of the generated states (`QState.ofNat`, `QState.ofNat_ctorIdx`); the elaborator never
reduces a branch. -/
theorem sourceState_next (q : QState) (b : Bool) :
    (step (sourceState q) b).2 = sourceState (qdelta q b).2 := by
  have key : ∀ n, n < 447 → ∀ b : Bool,
      (step (sourceState (QState.ofNat n)) b).2 = sourceState (qdelta (QState.ofNat n) b).2 := by
    decide +kernel
  have hlt : q.ctorIdx < 447 := by cases q <;> decide
  have h := key q.ctorIdx hlt b
  rw [QState.ofNat_ctorIdx] at h
  exact h

/-- Full one-step agreement, pairing the existing written-bit theorem with
the next-state bridge required by the inter-station parent bond. -/
theorem sourceState_step (q : QState) (b : Bool) :
    step (sourceState q) b = ((qdelta q b).1, sourceState (qdelta q b).2) := by
  exact Prod.ext (Tile.Construction.Prefix.StationTemplateAgreement.sourceState_writtenBit q b)
    (sourceState_next q b)

end Tile.Construction.Prefix.StationHandoffTransition



end

-- source: Tile.Construction.Passes.Out.OutgoingSource
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

/-- Choice and deterministic sources use the same suffix-indexed pitch.
Only the origin recursion and the literal source shifts are unfolded. -/
theorem cbp_driver_origin_eq (side : Fin 4) (odd : Bool) (n : Nat) :
    (cbpData side odd).driver.origin n =
      (Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change Position.translate (pos (-32) 0 0) ((cbpData side odd).driver.origin n) =
        Position.translate (pos (-32) 0 0)
            ((Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n)
      exact congrArg (Position.translate (pos (-32) 0 0)) ih

theorem cbpStationOrigin_eq (side : Fin 4) (odd : Bool) (length column : Nat) :
    cbpStationOrigin side odd length column = columnOrigin length column := by
  simp only [cbpStationOrigin,columnOrigin,stationOrigin,cbp_driver_origin_eq]

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.Dispatch

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource.Dispatch

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticF

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

end Tile.Construction.Passes.Out.OutgoingSource.StaticF

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Simulation

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

end Tile.Construction.Passes.Out.OutgoingSource.PaperStatic



end

-- source: Tile.Construction.Prefix.Source
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Source

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History

open Tile.Construction.Prefix.DecoderWitness

universe u

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

namespace SelectStationRole

end SelectStationRole

namespace SelectReturnRole

end SelectReturnRole

/-- The arbitrary-word structural run agrees with the existing Q6 driver,
using the checked one-step bridge and list induction, without enumerating words. -/
theorem q6Run_sourceState (state : Q6serGen.QState) (word : List Bool) :
    q6Run (Q6serGen.sourceState state) word =
      ((Tile.Construction.Prefix.ReaderWord.qrun state word).1,
          Q6serGen.sourceState (Tile.Construction.Prefix.ReaderWord.qrun state word).2) := by
  induction word generalizing state with
  | nil => rfl
  | cons bit rest ih =>
    simp only [q6Run,Tile.Construction.Prefix.ReaderWord.qrun,
        Tile.Construction.Prefix.StationHandoffTransition.sourceState_step,ih]

namespace ReceiverContext

variable {code : CanonicalTargetCode 2}

end ReceiverContext

namespace AuthSource

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

end AuthSource

namespace SourceTransport

open Tile.Construction.Passes.Out.OutgoingSource

end SourceTransport

end

end Tile.Construction.Prefix.Source



end

-- source: Tile.Construction.Prefix.Encoding
section

set_option autoImplicit false

namespace Tile.Construction.Prefix

open Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord

open Q6serGen

open Tile.Construction.Prefix.ReaderWord

open Tile.Construction.Prefix.ReaderTriggerWord

open Tile.Construction.Select.SiteIndex (bits bits_nil bits_cons bits_append)

theorem restoreCounter_ne_nil
    {c : List (Bool × Bool)} (h : c ≠ []) : q6RestoreCounter c ≠ [] := by
  cases c with
  | nil => exact (h rfl).elim
  | cons x xs => simp [q6RestoreCounter]

theorem counterFields_length
    (ss : Option Nat) (i : Nat)
    (cs : List (List (Bool × Bool))) :
    (counterFields ss i cs).length = cs.length := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih => simp [counterFields, ih]

theorem pairsIn_restoreCounter
    (c : List (Bool × Bool)) :
    pairsIn (q6RestoreCounter c) = pairsOut c := by
  induction c with
  | nil => rfl
  | cons x xs ih =>
      change
        (bitSym x.1 ++ bitSym x.1) ++ pairsIn (q6RestoreCounter xs) =
          (bitSym x.1 ++ bitSym x.1) ++ pairsOut xs
      rw [ih]

theorem fieldsOut_counterFields
    (ss : Option Nat) :
    ∀ (i : Nat) (cs : List (List (Bool × Bool))),
      fieldsOut (counterFields ss i cs) =
        fieldsIn ((cs.map q6RestoreCounter).map fun c => (false, c))
  | _, [] => rfl
  | i, c :: cs => by
      change
        (sepSym false ++ pairsOut c) ++
            fieldsOut (counterFields ss (i + 1) cs) =
          (sepSym false ++ pairsIn (q6RestoreCounter c)) ++
            fieldsIn ((cs.map q6RestoreCounter).map fun c => (false, c))
      rw [pairsIn_restoreCounter c,
        fieldsOut_counterFields ss (i + 1) cs]

theorem bits_cbSyms_fields
    (ss : Option Nat) :
    ∀ (i : Nat) (cs : List (List (Bool × Bool))),
      bits (cbSyms ss i cs) = fieldsIn (counterFields ss i cs)
  | _, [] => rfl
  | i, c :: cs => by
      rw [cbSyms, bits_cons, bits_append, Tile.Construction.Seed.Input.bits_cnts,
        bits_cbSyms_fields ss (i + 1) cs]
      simp [counterFields, fieldsIn, Tile.Construction.Select.Select.encF, sepSym]

theorem pfx_cb_restore
    (ss : Option Nat) (i : Nat)
    (cb : List (List (Bool × Bool))) :
    (cbSyms ss i cb).map pfxSym = cbSyms none i (q6RestoreCB cb) := by
  change
    (cbSyms ss i cb).map pfxSym =
      cbSyms none i (cb.map (List.map fun x => (x.1, x.1)))
  exact pfx_cb ss i cb

theorem qrun_append_eq
    {s s₁ s₂ : QState} {u v u' v' : List Bool}
    (hu : qrun s u = (u', s₁))
    (hv : qrun s₁ v = (v', s₂)) :
    qrun s (u ++ v) = (u' ++ v', s₂) := by
  rw [qrun_append, hu, hv]

theorem counter_input_bits
    (ss : Option Nat) (c₀ : List (Bool × Bool))
    (cs : List (List (Bool × Bool))) :
    bits (cbSyms ss 0 (c₀ :: cs) ++ [Sym.S false]) =
      sepSym (decide (ss = some 0)) ++ pairsIn c₀ ++
        fieldsIn (counterFields ss 1 cs) ++ sepSym false := by
  rw [bits_append, bits_cbSyms_fields ss 0 (c₀ :: cs)]
  simp [counterFields, fieldsIn, bits_cons, bits_nil,
    Tile.Construction.Select.Select.encF, sepSym, List.append_assoc]

theorem counter_output_bits
    (ss : Option Nat) (c₀ : List (Bool × Bool))
    (cs : List (List (Bool × Bool))) :
    sepSym false ++ pairsOut c₀ ++
        fieldsOut (counterFields ss 1 cs) ++ sepSym false =
      bits ((cbSyms ss 0 (c₀ :: cs) ++ [Sym.S false]).map pfxSym) := by
  rw [fieldsOut_counterFields ss 1 cs]
  rw [List.map_append, pfx_cb_restore ss 0 (c₀ :: cs),
    bits_append, Tile.Construction.Seed.Input.bits_cbSyms_none]
  simp [q6RestoreCB, fieldsIn, pairsIn_restoreCounter,
    bits_cons, bits_nil, Tile.Construction.Select.Select.encF, sepSym, pfxSym,
    List.append_assoc]

theorem counter_bits_output
    (ss : Option Nat) (c₀ : List (Bool × Bool))
    (cs : List (List (Bool × Bool))) (hcs : cs.length = 14) :
    qrun qMark (bits (cbSyms ss 0 (c₀ :: cs) ++ [Sym.S false])) =
      (bits ((cbSyms ss 0 (c₀ :: cs) ++ [Sym.S false]).map pfxSym),
       qBody) := by
  have hfields : (counterFields ss 1 cs).length = 14 := by
    calc
      (counterFields ss 1 cs).length = cs.length :=
        counterFields_length ss 1 cs
      _ = 14 := hcs
  calc
    qrun qMark (bits (cbSyms ss 0 (c₀ :: cs) ++ [Sym.S false])) =
        qrun qMark
          (sepSym (decide (ss = some 0)) ++ pairsIn c₀ ++
            fieldsIn (counterFields ss 1 cs) ++ sepSym false) := by
      rw [counter_input_bits ss c₀ cs]
    _ = (sepSym false ++ pairsOut c₀ ++
          fieldsOut (counterFields ss 1 cs) ++ sepSym false,
         qBody) :=
      counterBlock_restore (decide (ss = some 0)) c₀
        (counterFields ss 1 cs) hfields
    _ = (bits ((cbSyms ss 0 (c₀ :: cs) ++ [Sym.S false]).map pfxSym),
         qBody) := by
      rw [counter_output_bits ss c₀ cs]

theorem header_output : ∀ d₀ d₁ : Bool,
    qrun qInitial (true :: bits [Sym.D d₀, Sym.D d₁]) =
      (true :: bits ([Sym.D d₀, Sym.D d₁].map pfxSym), qMark) := by
  decide +kernel

theorem body_symbol_output
    (x : Sym) (hx : Tile.Construction.Seed.Input.BodyOK x) :
    qrun qBody (Tile.Construction.Select.Select.encF x) =
      (Tile.Construction.Select.Select.encF (pfxSym x), qBody) := by
  cases x with
  | D b =>
      cases b <;> decide +kernel
  | cnt b a =>
      exfalso
      simpa [Tile.Construction.Seed.Input.BodyOK, Tile.Construction.Seed.Input.toBody,
        Tile.Construction.Select.Select.encF, Tile.Construction.Select.Select.enc,
            bodySymbolBits] using hx
  | S mark =>
      exfalso
      simpa [Tile.Construction.Seed.Input.BodyOK, Tile.Construction.Seed.Input.toBody,
        Tile.Construction.Select.Select.encF, Tile.Construction.Select.Select.enc,
            bodySymbolBits] using hx
  | B star dagger =>
      cases star <;> cases dagger <;> decide +kernel
  | SEG live =>
      cases live <;> decide +kernel
  | flag mark em t =>
      cases mark <;> cases em <;> cases t <;> decide +kernel
  | P b =>
      exfalso
      simpa [Tile.Construction.Seed.Input.BodyOK, Tile.Construction.Seed.Input.toBody,
        Tile.Construction.Select.Select.encF, Tile.Construction.Select.Select.enc,
            bodySymbolBits] using hx
  | E =>
      exfalso
      simpa [Tile.Construction.Seed.Input.BodyOK, Tile.Construction.Seed.Input.toBody,
        Tile.Construction.Select.Select.encF, Tile.Construction.Select.Select.enc,
            bodySymbolBits] using hx

theorem body_output
    (l : List Sym) (h : ∀ x ∈ l, Tile.Construction.Seed.Input.BodyOK x) :
    qrun qBody (bits l) = (bits (l.map pfxSym), qBody) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
      calc
        qrun qBody (bits (x :: l)) =
            qrun qBody (Tile.Construction.Select.Select.encF x ++ bits l) := by
          rw [bits_cons]
        _ = (Tile.Construction.Select.Select.encF (pfxSym x) ++ bits (l.map pfxSym),
             qBody) := by
          rw [qrun_append,
            body_symbol_output x (h x List.mem_cons_self),
            ih (fun y hy => h y (List.mem_cons_of_mem x hy))]
        _ = (bits ((x :: l).map pfxSym), qBody) := by
          rw [List.map_cons, bits_cons]

theorem bodySyms_ok (c : Content) (mk : Marks) :
    ∀ x ∈ bodySyms c mk, Tile.Construction.Seed.Input.BodyOK x := by
  intro x hx
  simp only [bodySyms, List.mem_cons] at hx
  rcases hx with rfl | hx
  · simp [Tile.Construction.Seed.Input.BodyOK, Tile.Construction.Seed.Input.toBody,
      Tile.Construction.Select.Select.encF, Tile.Construction.Select.Select.enc, bodySymbolBits]
  · exact Tile.Construction.Seed.Input.recsFrom_body c mk 1 c.n x hx

theorem body_separator_output :
    qrun qBody (sepSym false) =
      (sepSym false, QState.q_P_15_0_p) := by
  decide +kernel

theorem probe_bit_output : ∀ b : Bool,
    qrun QState.q_P_15_0_p (bitSym b) =
      (bitSym b, QState.q_P_15_0_p) := by
  decide +kernel

theorem probe_separator_output :
    qrun QState.q_P_15_0_p (sepSym false) =
      (sepSym false, QState.q_E_15_0_p) := by
  decide +kernel

theorem end_output :
    qrun QState.q_E_15_0_p endSym =
      (endSym, QState.q_DONE_15_0_p) := by
  decide +kernel

theorem probeBits_output (ds : List Bool) :
    qrun QState.q_P_15_0_p (probeBits ds) =
      (probeBits ds, QState.q_P_15_0_p) := by
  induction ds with
  | nil => rfl
  | cons b ds ih =>
      change qrun QState.q_P_15_0_p (bitSym b ++ probeBits ds) =
        (bitSym b ++ probeBits ds, QState.q_P_15_0_p)
      rw [qrun_append, probe_bit_output b, ih]

theorem probeTail_output (ds : List Bool) :
    qrun QState.q_P_15_0_p (probeTail ds) =
      (probeTail ds, QState.q_DONE_15_0_p) := by
  unfold probeTail
  rw [qrun_append, qrun_append, probeBits_output,
    probe_separator_output, end_output]

theorem bits_probe (ds : List Bool) :
    bits (ds.map Sym.P) = probeBits ds := by
  induction ds with
  | nil => rfl
  | cons b ds ih =>
      rw [List.map_cons, bits_cons, ih]
      simp [probeBits, Tile.Construction.Select.Select.encF, bitSym]

theorem post_bits (c : Content) :
    bits (postSyms c) = sepSym false ++ probeTail c.probe := by
  simp [postSyms, bits_cons, bits_append, bits_probe,
    Tile.Construction.Select.Select.encF, Tile.Construction.Select.Select.enc,
    probeTail, sepSym, endSym, List.append_assoc]

theorem post_map (c : Content) :
    (postSyms c).map pfxSym = postSyms c := by
  simp [postSyms, pfxSym]

theorem post_output (c : Content) :
    qrun qBody (bits (postSyms c)) =
      (bits ((postSyms c).map pfxSym), QState.q_DONE_15_0_p) := by
  calc
    qrun qBody (bits (postSyms c)) =
        qrun qBody (sepSym false ++ probeTail c.probe) := by
      rw [post_bits c]
    _ = (sepSym false ++ probeTail c.probe,
         QState.q_DONE_15_0_p) := by
      rw [qrun_append, body_separator_output, probeTail_output]
    _ = (bits ((postSyms c).map pfxSym),
         QState.q_DONE_15_0_p) := by
      rw [post_map c, post_bits c]

theorem render_bits_split
    (c : Content) (mk : Marks)
    (c₀ : List (Bool × Bool)) (cs : List (List (Bool × Bool)))
    (hcb : c.cb = c₀ :: cs) :
    true :: bits (render c mk) =
      (((true :: bits [Sym.D c.dig.1, Sym.D c.dig.2]) ++
          bits (cbSyms mk.sstar 0 (c₀ :: cs) ++ [Sym.S false])) ++
        bits (bodySyms c mk)) ++
      bits (postSyms c) := by
  simp [render, preSyms, bodySyms, hcb, bits_append,
    bits_cons, bits_nil, List.append_assoc]

theorem pfx_bits_split
    (c : Content) (mk : Marks)
    (c₀ : List (Bool × Bool)) (cs : List (List (Bool × Bool)))
    (hcb : c.cb = c₀ :: cs) :
    (((true :: bits ([Sym.D c.dig.1, Sym.D c.dig.2].map pfxSym)) ++
          bits ((cbSyms mk.sstar 0 (c₀ :: cs) ++ [Sym.S false]).map pfxSym)) ++
        bits ((bodySyms c mk).map pfxSym)) ++
      bits ((postSyms c).map pfxSym) =
        true :: bits (render c.restore (pfxMarks mk)) := by
  rw [← pfx_pass c mk]
  simp [pfxPass, render, preSyms, bodySyms, hcb,
    List.map_append, bits_append, bits_cons, bits_nil,
    List.append_assoc]

theorem qrun_render_pfx
    (c : Content) (mk : Marks) (h15 : c.cb.length = 15) :
    qrun qInitial (true :: bits (render c mk)) =
      (true :: bits (render c.restore (pfxMarks mk)),
       QState.q_DONE_15_0_p) := by
  cases hcb : c.cb with
  | nil =>
      simp [hcb] at h15
  | cons c₀ cs =>
      have hcs : cs.length = 14 := by
        rw [hcb] at h15
        simp only [List.length_cons] at h15
        omega
      have hhc :=
        qrun_append_eq
          (header_output c.dig.1 c.dig.2)
          (counter_bits_output mk.sstar c₀ cs hcs)
      have hhcb :=
        qrun_append_eq hhc
          (body_output (bodySyms c mk) (bodySyms_ok c mk))
      have hfull := qrun_append_eq hhcb (post_output c)
      rw [render_bits_split c mk c₀ cs hcb]
      rw [hfull]
      exact congrArg
        (fun w : List Bool => (w, QState.q_DONE_15_0_p))
        (pfx_bits_split c mk c₀ cs hcb)

theorem q6Run_render_pfx
    (c : Content) (mk : Marks) (h15 : c.cb.length = 15) :
    Tile.Construction.Prefix.Source.q6Run Tile.Construction.Prefix.State.State.head
        (true :: bits (render c mk)) =
      (true :: bits (render c.restore (pfxMarks mk)),
       Tile.Construction.Prefix.State.State.done) := by
  calc
    Tile.Construction.Prefix.Source.q6Run Tile.Construction.Prefix.State.State.head
        (true :: bits (render c mk)) =
      Tile.Construction.Prefix.Source.q6Run
        (Q6serGen.sourceState Q6serGen.qInitial)
        (true :: bits (render c mk)) := by
      rfl
    _ = ((Tile.Construction.Prefix.ReaderWord.qrun Q6serGen.qInitial
          (true :: bits (render c mk))).1,
         Q6serGen.sourceState
          (Tile.Construction.Prefix.ReaderWord.qrun Q6serGen.qInitial
            (true :: bits (render c mk))).2) :=
      Tile.Construction.Prefix.Source.q6Run_sourceState Q6serGen.qInitial _
    _ = (true :: bits (render c.restore (pfxMarks mk)),
         Tile.Construction.Prefix.State.State.done) := by
      rw [qrun_render_pfx c mk h15]
      rfl

theorem codeContent_restore
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (dig : Bool × Bool) (cb : List (List (Bool × Bool)))
    (probe : List Bool) :
    (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe).restore =
      Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig (q6RestoreCB cb)
          probe := by
  rfl

theorem pfxMarks_selInMarks (p : Nat) (seg : Fin 4) :
    pfxMarks (selInMarks (p, seg)) = selInMarks (p, seg) := by
  rfl

theorem q6Run_rowWord
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (dig : Bool × Bool) (cb : List (List (Bool × Bool)))
    (probe : List Bool) (p : Nat) (seg : Fin 4)
    (h15 : cb.length = 15) :
    Tile.Construction.Prefix.Source.q6Run Tile.Construction.Prefix.State.State.head
        (Tile.Construction.Select.Payload.rowWord code hcode dig cb probe p seg) =
      (Tile.Construction.Select.Payload.rowWord code hcode dig (q6RestoreCB cb)
         probe p seg,
       Tile.Construction.Prefix.State.State.done) := by
  simpa [Tile.Construction.Select.Payload.rowWord, codeContent_restore,
    pfxMarks_selInMarks] using
    q6Run_render_pfx
      (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe)
      (selInMarks (p, seg)) h15

theorem framed_restore
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (dig : Bool × Bool) (cb : List (List (Bool × Bool)))
    (probe : List Bool)
    (h : Tile.Construction.Select.Select.Framed
      (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe)) :
    Tile.Construction.Select.Select.Framed
      (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
        (q6RestoreCB cb) probe) := by
  change cb.length = 15 ∧ (∀ x ∈ cb, x ≠ []) ∧ probe ≠ [] at h
  change (q6RestoreCB cb).length = 15 ∧
    (∀ x ∈ q6RestoreCB cb, x ≠ []) ∧ probe ≠ []
  rcases h with ⟨hlen, hnonempty, hprobe⟩
  refine ⟨?_, ?_, hprobe⟩
  · simpa [q6RestoreCB] using hlen
  · intro x hx
    change x ∈ cb.map q6RestoreCounter at hx
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    exact restoreCounter_ne_nil (hnonempty y hy)

theorem width_restore
    (W : Nat) (cb : List (List (Bool × Bool)))
    (h : ∀ x ∈ cb, x.length = W) :
    ∀ x ∈ q6RestoreCB cb, x.length = W := by
  intro x hx
  change x ∈ cb.map q6RestoreCounter at hx
  rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
  calc
    (q6RestoreCounter y).length = y.length := by
      simp [q6RestoreCounter]
    _ = W := h y hy

/-- Q6 restores every working counter digit, clears the non-LIVE marks, and
therefore preserves the SELECT encoding represented by its restored counter
witness. -/
theorem q6Run_head_encodes
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (W : Nat) (v : List Bool) (p : Nat) (seg : Fin 4)
    (h : Tile.Construction.Select.Payload.Encodes code hcode W v p seg) :
    Tile.Construction.Select.Payload.Encodes code hcode W
      (Tile.Construction.Prefix.Source.q6Run Tile.Construction.Prefix.State.State.head v).1 p
          seg := by
  rcases h with
    ⟨hp, dig, cb, probe, hframed, hwidth, rfl⟩
  have h15 : cb.length = 15 := hframed.1
  refine ⟨hp, dig, q6RestoreCB cb, probe, ?_, ?_, ?_⟩
  · exact framed_restore code hcode dig cb probe hframed
  · exact width_restore W cb hwidth
  · simpa using
      congrArg Prod.fst
        (q6Run_rowWord code hcode dig cb probe p seg h15)

end Tile.Construction.Prefix



end

-- source: Tile.Construction.Tower.PredCell
section

set_option autoImplicit false

namespace Tile.Construction.Tower.PredCell

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem cell_of_last {α : Type} {l : List (Position 3 × α)} {p : Position 3}
    (hl : (l.getLast?).map Prod.fst = some p) (k : Nat) (hk : k + 1 = l.length) :
    (l[k]'(Nat.lt_of_lt_of_eq (Nat.lt_succ_self k) hk)).1 = p := by
  rw [List.getLast?_eq_getElem?] at hl
  have hk' : l.length - 1 = k := by omega
  rw [hk', List.getElem?_eq_getElem (by omega)] at hl
  simpa using hl

theorem shift_place (f : Tile.Construction.Passes.Out.OutgoingSource.NativeFrame)
    (v u : Position 3) :
    (f.shift v).place u = f.place (v + u) := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.shift
      Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.place
  rw [QuarterTurn.rotatePosition_add]
  simp only [Position.translate]
  abel

/-- The return head piece ends at `(0,18,0)`. -/
theorem headPiece_last :
    (Tile.Construction.Passes.Out.BtermLiftJ.headPiece.getLast?).map Prod.fst =
        some ((0, 18, 0) : Tile.Construction.Passes.Out.BtermLiftJ.Pt) := by
  rfl

theorem bodyM_last (m : Nat) :
    ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM m).getLast?).map Prod.fst =
      some (Tile.Checker.TreeStock.pos (-1) 18 0) := by
  have hne : Tile.Construction.Passes.Out.BtermLiftJ.headPiece ≠ [] := by
    intro h
    have := headPiece_last
    rw [h] at this
    cases this
  unfold Tile.Construction.Passes.Out.BtermLiftJ.bodyM
  rw [List.getLast?_append_of_ne_nil _ (by simp [hne]),
    List.getLast?_append_of_ne_nil _ (by simp [hne]),
    List.getLast?_append_of_ne_nil _ (by simp [hne]), List.getLast?_map]
  revert hne
  generalize hp : Tile.Construction.Passes.Out.BtermLiftJ.headPiece.getLast? = o
  intro _
  have := headPiece_last
  rw [hp] at this
  cases o with
  | none => cases this
  | some x =>
    simp only [Option.map_some, Option.some.injEq] at this ⊢
    simp only [Tile.Construction.Passes.Out.BtermLiftJ.toMove,
        Tile.Construction.Passes.Out.BtermLiftJ.P, Tile.Construction.Passes.Out.BtermLiftJ.sh, this]
    funext axis
    fin_cases axis <;> simp [Tile.Checker.TreeStock.pos]

theorem return_position (r : SelectReturnRole) :
    r.position = r.frame.place ((r.moves[r.index.val]'r.index.isLt).1) := rfl

theorem getElem_congr_list {α : Type} {l l' : List α} (h : l = l') {i j : Nat} (hij : i = j)
    (hi : i < l.length) (hj : j < l'.length) : l[i] = l'[j] := by
  subst h
  subst hij
  rfl

end

end Tile.Construction.Tower.PredCell



end

-- source: Tile.Construction.Select.Input
section

set_option autoImplicit false

namespace Tile.Construction.Select.Input

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ReceiverInput

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

theorem parent_rank_lt (child parent : history.NonseedOccurrence)
    (href : (raw.parent child).atom.ref = .birth (history.rank parent)) :
    history.rank parent < history.rank child := by
  have h := (raw.parent child).atom.earlier
  rw [href] at h
  exact h

theorem fromReceiver_transfer (ancestry : AuthenticatedAncestry raw)
    {parent child : history.NonseedOccurrence}
    {word word' : Tile.Construction.Passes.Out.OutgoingSource.WordVersion} {side side' : Fin 4}
        {odd odd' : Bool}
    {frame frame' : Tile.Construction.Passes.Out.OutgoingSource.NativeFrame}
    (hlt : history.rank parent < history.rank child)
    (h : FromReceiver (hcode := hcode) (hseed := hseed) ancestry parent word side odd frame)
    (hw : word = word') (hs : side = side') (ho : odd = odd') (hf : frame = frame') :
    FromReceiver (hcode := hcode) (hseed := hseed) ancestry child word' side' odd' frame' := by
  subst hw hs ho hf
  obtain ⟨src, context, index, hr, rest⟩ := h
  exact ⟨src, context, index, lt_trans hr hlt, rest⟩

/-- Every local SELECT station edge keeps the input word, side, parity and frame. -/
theorem stationEdge_keeps {before after : SelectStationRole}
    (edge : SelectStationEdge before after) :
    before.word = after.word ∧ before.side = after.side ∧ before.odd = after.odd ∧
      before.frame = after.frame := by
  cases edge with
  | serial word side odd frame => exact ⟨word, side, odd, frame⟩
  | pending refinement => exact ⟨refinement.1, refinement.2.1, refinement.2.2.1,
      refinement.2.2.2.1⟩
  | nextColumn word side odd frame => exact ⟨word, side, odd, frame⟩

/-- **Every registered SELECT station reads its receiver's normalized word.** -/
theorem select_station_input (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (role : SelectStationRole)
      (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration child).source = .selectStation role choice →
      FromReceiver (hcode := hcode) (hseed := hseed) ancestry child
        role.word role.side role.odd role.frame := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro role choice hsrc
  rcases ancestry.source_edge child with hinit | ⟨parent, href, hedge⟩
  · rw [hsrc] at hinit
    simp only [AuthSource.Initial] at hinit
  · have hlt := parent_rank_lt child parent href
    rw [hsrc] at hedge
    generalize hps : (ancestry.registration parent).source = ps at hedge
    cases hedge with
    | receiverSelect context index _ _ word side parity frame =>
        exact ⟨parent, context, index, hlt, hps, word, side, parity, frame⟩
    | selectStation before _ oldChoice _ edge =>
        rw [← hn] at ih
        obtain ⟨hw, hs, ho, hf⟩ := stationEdge_keeps edge
        exact fromReceiver_transfer ancestry hlt (ih _ hlt parent rfl before oldChoice hps)
          hw hs ho hf

/-- **Every registered SELECT return reads its receiver's normalized word.** -/
theorem select_return_input (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (role : SelectReturnRole)
      (choice : Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration child).source = .selectReturn role choice →
      FromReceiver (hcode := hcode) (hseed := hseed) ancestry child
        role.word role.side role.odd role.frame := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro role choice hsrc
  rcases ancestry.source_edge child with hinit | ⟨parent, href, hedge⟩
  · rw [hsrc] at hinit
    simp only [AuthSource.Initial] at hinit
  · have hlt := parent_rank_lt child parent href
    rw [hsrc] at hedge
    generalize hps : (ancestry.registration parent).source = ps at hedge
    cases hedge with
    | selectReset before _ _ edge =>
        obtain ⟨hw, hs, ho, hf, -⟩ := edge
        exact fromReceiver_transfer ancestry hlt
          (select_station_input ancestry parent before (some choice) hps) hw hs ho hf
    | selectReturn before _ _ edge =>
        rw [← hn] at ih
        obtain ⟨hw, hs, ho, hf, -⟩ := edge
        exact fromReceiver_transfer ancestry hlt (ih _ hlt parent rfl before choice hps)
          hw hs ho hf

end

end Tile.Construction.Select.Input



end

-- source: Tile.Construction.Invariant.SourceAncestry
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.SourceAncestry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- An ancestor is not later. -/
theorem anc_rank_le {a b : history.NonseedOccurrence} (h : Anc raw a b) :
    history.rank a ≤ history.rank b := by
  induction h with
  | refl => exact le_refl _
  | tail _ hbc ih => exact le_trans ih (Nat.le_of_lt (parentOf_rank_lt hbc))

/-- Every local SELECT station edge keeps the input word, side, parity and frame, and either
advances one slot in the same column or enters the first slot of the next column. -/
theorem stationEdge_facts {before after : SelectStationRole}
    (edge : SelectStationEdge before after) :
    before.word = after.word ∧ before.side = after.side ∧ before.odd = after.odd ∧
      before.frame = after.frame ∧
      ((after.slot.val = before.slot.val + 1 ∧ after.column.val = before.column.val) ∨
        (after.slot.val = 0 ∧ after.column.val = before.column.val + 1 ∧
          before.slot.val + 1 = ((Tile.Construction.Passes.Out.OutgoingSource.cbpData before.side
              before.odd).slots
            before.trace.row.b before.trace.row.bp).length)) :=
  match edge with
  | .serial _ _ word side odd frame column _ _ _ next =>
      ⟨word, side, odd, frame, Or.inl ⟨next, column.symm⟩⟩
  | .pending _ _ refinement next =>
      ⟨refinement.1, refinement.2.1, refinement.2.2.1, refinement.2.2.2.1,
        Or.inl ⟨next, refinement.2.2.2.2.1.symm⟩⟩
  | .nextColumn _ _ word side odd frame last first column _ _ =>
      ⟨word, side, odd, frame, Or.inr ⟨first, column, last⟩⟩

end

end Tile.Construction.Invariant.SourceAncestry



end

-- source: Tile.Construction.Tower.BlockedOccupied
section

set_option autoImplicit false

namespace Tile.Construction.Tower.BlockedOccupied

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.PredCell

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem mem_take_map {α β : Type} {l : List α} {g : α → β} {i : Nat} {q : β}
    (h : q ∈ (l.take i).map g) : ∃ (k : Nat) (hk : k < l.length), k < i ∧ g l[k] = q := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  obtain ⟨k, hk, rfl⟩ := List.mem_take_iff_getElem.mp ha
  exact ⟨k, by omega, by omega, rfl⟩

theorem take_map_mem {α β : Type} {l : List α} {g : α → β} {i k : Nat} (hk : k < l.length)
    (hki : k < i) : g l[k] ∈ (l.take i).map g :=
  List.mem_map.mpr ⟨l[k], List.mem_take_iff_getElem.mpr ⟨k, by omega, rfl⟩, rfl⟩

/-- One step of a prefix: a cell of the first `i+1` entries is among the first `i` or is
entry `i`. -/
theorem prefix_step {α β : Type} {l : List α} {g : α → β} {i : Nat} (hi : i < l.length) {q : β}
    (h : q ∈ (l.take (i+1)).map g) : q ∈ (l.take i).map g ∨ q = g l[i] := by
  obtain ⟨k, hk, hki, rfl⟩ := mem_take_map h
  rcases Nat.lt_or_ge k i with hlt | hge
  · exact Or.inl (take_map_mem hk hlt)
  · have : k = i := by omega
    subst this
    exact Or.inr rfl

theorem take_zero_map {α β : Type} {l : List α} {g : α → β} {q : β}
    (h : q ∈ (l.take 0).map g) : False := by
  simp at h

theorem cellsBefore_step {l : List StringMove} {i j : Nat} (hi : i < l.length) (hj : j = i + 1)
    {q : Position 3} (h : q ∈ cellsBefore l j) : q ∈ cellsBefore l i ∨ q = l[i].1 := by
  subst hj
  exact prefix_step hi h

theorem cellsBefore_zero {l : List StringMove} {j : Nat} (hj : j = 0) {q : Position 3}
    (h : q ∈ cellsBefore l j) : False := by
  subst hj
  exact take_zero_map h

theorem mem_q6_earlier (context : ReceiverContext code) (c : Fin context.original.bits.length)
    {q : Position 3}
    (h : q ∈ ((List.finRange context.original.bits.length).filter
      (fun d => decide (d.val < c.val))).flatMap (fun d => (context.q6Moves d).map Prod.fst)) :
    ∃ d : Fin context.original.bits.length, d.val < c.val ∧ q ∈
        (context.q6Moves d).map Prod.fst := by
  obtain ⟨d, hd, hq⟩ := List.mem_flatMap.mp h
  refine ⟨d, ?_, hq⟩
  have := (List.mem_filter.mp hd).2
  simpa using this

theorem q6_earlier_mem (context : ReceiverContext code) (c d : Fin context.original.bits.length)
    (hd : d.val < c.val) {q : Position 3} (hq : q ∈ (context.q6Moves d).map Prod.fst) :
    q ∈ ((List.finRange context.original.bits.length).filter
      (fun d => decide (d.val < c.val))).flatMap (fun d => (context.q6Moves d).map Prod.fst) :=
  List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨List.mem_finRange d, by simpa using hd⟩, hq⟩

theorem mem_apex_earlier (context : ReceiverContext code) (j : Nat) {q : Position 3}
    (h : q ∈ ((List.finRange 55).filter (fun k => decide (k.val < j))).map
      (fun k => (context.apexMove hcode hseed k).1)) :
    ∃ k : Fin 55, k.val < j ∧ (context.apexMove hcode hseed k).1 = q := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
  exact ⟨k, by simpa using (List.mem_filter.mp hk).2, rfl⟩

theorem apex_earlier_mem (context : ReceiverContext code) (j : Nat) (k : Fin 55) (hk : k.val < j) :
    (context.apexMove hcode hseed k).1 ∈ ((List.finRange 55).filter
        (fun k => decide (k.val < j))).map
      (fun k => (context.apexMove hcode hseed k).1) :=
  List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_finRange k, by simpa using hk⟩, rfl⟩

/-- **Prior step along a receiver edge.** -/
theorem receiver_prior_step {context : ReceiverContext code}
    {before after : ReceiverRole hcode hseed context} (h : ReceiverEdge before after)
    {q : Position 3} (hq : q ∈ receiverPrior context after) :
    q ∈ receiverPrior context before ∨ q = before.move.1 := by
  cases h with
  | q6 c i j next =>
    simp only [receiverPrior] at hq ⊢
    rcases List.mem_append.mp hq with hq | hq
    · exact Or.inl (List.mem_append_left _ hq)
    · rcases cellsBefore_step i.isLt next hq with hq | hq
      · exact Or.inl (List.mem_append_right _ hq)
      · exact Or.inr hq
  | q6Column c d i j column last first =>
    simp only [receiverPrior] at hq ⊢
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨e, he, hqe⟩ := mem_q6_earlier context d hq
      rcases Nat.lt_or_ge e.val c.val with hlt | hge
      · exact Or.inl (List.mem_append_left _ (q6_earlier_mem context c e hlt hqe))
      · obtain rfl : e = c := Fin.ext (by omega)
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hqe
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
        rcases Nat.lt_or_ge k i.val with hki | hki
        · exact Or.inl (List.mem_append_right _ (take_map_mem hk hki))
        · have : k = i.val := by omega
          subst this
          exact Or.inr rfl
    · exact (cellsBefore_zero first hq).elim
  | q6Chain c i j column last first => exact (cellsBefore_zero first hq).elim
  | chain i j next => exact cellsBefore_step i.isLt next hq
  | chainProbe i row j last zero first => exact (cellsBefore_zero first hq).elim
  | probe row i j next => exact cellsBefore_step i.isLt next hq
  | probeReset row reset i j same last first => exact (cellsBefore_zero first hq).elim
  | reset row i j next => exact cellsBefore_step i.isLt next hq
  | resetProbe reset row i j next last first => exact (cellsBefore_zero first hq).elim
  | probeApex row i apex terminal last first =>
    simp only [receiverPrior] at hq
    obtain ⟨k, hk, -⟩ := mem_apex_earlier context apex.val hq
    omega
  | apex i j next =>
    simp only [receiverPrior] at hq ⊢
    obtain ⟨k, hk, rfl⟩ := mem_apex_earlier context j.val hq
    rcases Nat.lt_or_ge k.val i.val with hki | hki
    · exact Or.inl (apex_earlier_mem context i.val k hki)
    · obtain rfl : k = i := Fin.ext (by omega)
      exact Or.inr rfl
  | claim i tip =>
    simp only [receiverPrior] at hq ⊢
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hq
    rcases Nat.lt_or_ge k.val i.val with hki | hki
    · exact Or.inl (apex_earlier_mem context i.val k hki)
    · obtain rfl : k = i := Fin.ext (by have := k.isLt; omega)
      exact Or.inr rfl
  | claimRet i first => exact (cellsBefore_zero first hq).elim
  | ret i j next => exact cellsBefore_step i.isLt next hq
  | retCd i j last first => exact (cellsBefore_zero first hq).elim
  | cd i j next => exact cellsBefore_step i.isLt next hq

theorem station_prior (r : SelectStationRole) :
    (r.sourcePrefix.take r.slot.val).map Prod.fst =
      selPre r.side r.odd r.frame r.word.bits.length r.column.val r.trace.row r.slot.val := by
  unfold SelectStationRole.sourcePrefix selPre
  rw [← List.map_take, List.take_take, Nat.min_eq_left (Nat.le_succ _), List.map_map]
  rfl

theorem station_full (r : SelectStationRole) :
    r.sourcePrefix.map Prod.fst =
      selPre r.side r.odd r.frame r.word.bits.length r.column.val r.trace.row (r.slot.val+1) := by
  unfold SelectStationRole.sourcePrefix selPre
  rw [List.map_map]
  rfl

theorem station_position (r : SelectStationRole) :
    r.position = r.frame.place (Position.translate
      (cbpStationOrigin r.side r.odd r.word.bits.length r.column.val)
      (((cbpData r.side r.odd).slots r.trace.row.b r.trace.row.bp)[r.slot.val]'r.slot.isLt).1) := by
  simp only [SelectStationRole.position, SelectStationRole.localPosition, SelectStationRole.station,
    CbpStationRole.localPosition, CbpStationRole.sourceSlot]

/-- The SELECT prior step at `slot+1` of the same parameters. -/
theorem selPre_step (r : SelectStationRole) {q : Position 3}
    (h : q ∈ selPre r.side r.odd r.frame r.word.bits.length r.column.val r.trace.row
      (r.slot.val+1)) :
    q ∈ (r.sourcePrefix.take r.slot.val).map Prod.fst ∨ q = r.position := by
  rw [station_prior]
  unfold selPre at h ⊢
  rcases prefix_step r.slot.isLt h with h | h
  · exact Or.inl h
  · exact Or.inr (h.trans (station_position r).symm)

/-- `selPre_step` with the parameters given by equalities (no dependent rewriting). -/
theorem selPre_step' (r : SelectStationRole) {side : Fin 4} {odd : Bool} {frame : NativeFrame}
    {len col : Nat} {row : Tile.Construction.Select.Select.Row}
    (hs : r.side = side) (ho : r.odd = odd) (hf : r.frame = frame)
    (hl : r.word.bits.length = len) (hc : r.column.val = col) (hr : r.trace.row = row)
    {q : Position 3} (h : q ∈ selPre side odd frame len col row (r.slot.val+1)) :
    q ∈ (r.sourcePrefix.take r.slot.val).map Prod.fst ∨ q = r.position := by
  subst hs ho hf hl hc hr
  exact selPre_step r h

theorem moves_cells (r : SelectReturnRole) :
    r.moves.map Prod.fst = retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra := by
  unfold SelectReturnRole.moves retCells
  split_ifs
  · simp [Dispatch.CbpExit.extraMoves]
  · simp [Dispatch.CbpExit.returnMoves, List.map_map, Function.comp_def]

theorem extra_place (r : SelectReturnRole) :
    (r.exit.extraMoves.map fun m => r.frame.place m.1) =
      [r.frame.place (Position.translate
        (cbpStationOrigin r.side r.odd r.word.bits.length r.exit.column.val)
        (Tile.Checker.TreeStock.pos 31 2 0))] := by
  simp only [Dispatch.CbpExit.extraMoves, List.map_cons, List.map_nil]

theorem moves_place (r : SelectReturnRole) (k : Nat) :
    ((r.moves.take k).map fun m => r.frame.place m.1) =
      ((retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra).take k).map
        r.frame.place := by
  rw [← moves_cells, ← List.map_take, List.map_map]
  rfl

/-- The prior cells of a return role in parameter form. -/
theorem return_prior (r : SelectReturnRole) (choice : EntryRef) :
    (AuthSource.selectReturn (code := code) (hcode := hcode) (hseed := hseed) r choice).prior =
      retPrior r.side r.odd r.frame r.word.bits.length r.exit.column.val r.extra r.index.val := by
  show (if r.extra then [] else r.exit.extraMoves.map fun m => r.frame.place m.1) ++
      ((r.moves.take r.index.val).map fun m => r.frame.place m.1) = _
  rw [extra_place, moves_place]
  rfl

theorem getElem_of_map_eq {α β : Type} {l : List (α × β)} {c : List α} (e : l.map Prod.fst = c)
    (i : Nat) (hi : i < c.length) (hl : i < l.length) :
    c.get ⟨i, hi⟩ = (l.get ⟨i, hl⟩).1 := by
  subst e
  simp

theorem retCells_length (r : SelectReturnRole) :
    r.index.val < (retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra).length := by
  rw [← moves_cells, List.length_map]
  exact r.index.isLt

theorem return_position' (r : SelectReturnRole) :
    r.position = r.frame.place
      ((retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra)[r.index.val]'
        (retCells_length r)) := by
  have h := getElem_of_map_eq (moves_cells r) r.index.val (retCells_length r) r.index.isLt
  rw [List.get_eq_getElem] at h
  rw [h]
  rfl

theorem getElem_singleton_of {α : Type} {l : List α} {x : α} (hl : l = [x]) (i : Nat)
    (hi : i < l.length) : l[i] = x := by
  subst hl
  simp

/-- **The return prior step**, with parameters given by equalities. -/
theorem ret_prior_step (r : SelectReturnRole) {side : Fin 4} {odd : Bool} {frame : NativeFrame}
    {len col : Nat} (hs : r.side = side) (ho : r.odd = odd) (hf : r.frame = frame)
    (hl : r.word.bits.length = len) (hc : r.exit.column.val = col) {extra : Bool} {k : Nat}
    (hstep : (r.extra = extra ∧ k = r.index.val+1) ∨
      (r.extra = true ∧ extra = false ∧ r.index.val+1 = r.moves.length ∧ k = 0))
    {q : Position 3} (h : q ∈ retPrior side odd frame len col extra k) :
    q ∈ retPrior r.side r.odd r.frame r.word.bits.length r.exit.column.val r.extra r.index.val ∨
      q = r.position := by
  subst hs ho hf hl hc
  rcases hstep with ⟨hx, hk⟩ | ⟨hb, hx, -, hk⟩
  · subst hx hk
    unfold retPrior at h ⊢
    rcases List.mem_append.mp h with h | h
    · exact Or.inl (List.mem_append_left _ h)
    · rcases prefix_step (retCells_length r) h with h | h
      · exact Or.inl (List.mem_append_right _ h)
      · exact Or.inr (h.trans (return_position' r).symm)
  · subst hx hk
    right
    simp only [retPrior, Bool.false_eq_true, ↓reduceIte, List.take_zero, List.map_nil,
      List.append_nil, List.mem_singleton] at h
    rw [h, return_position' r]
    congr 1
    refine (getElem_singleton_of ?_ _ _).symm
    rw [hb]
    rfl

theorem retPrior_nil {side : Fin 4} {odd : Bool} {frame : NativeFrame} {len col : Nat}
    {extra : Bool} {k : Nat} (he : extra = true) (hk : k = 0) {q : Position 3}
    (h : q ∈ retPrior side odd frame len col extra k) : False := by
  subst he hk
  simp [retPrior] at h

theorem pieces_step {l l' : List StringMove} {F F' : NativeFrame} {i j : Nat} (hi : i < l.length)
    (hj : j = i + 1) (htake : l'.take j = l.take (i+1)) (hF : F' = F) {q : Position 3}
    (h : q ∈ (l'.take j).map fun m => F'.place m.1) :
    q ∈ (l.take i).map (fun m => F.place m.1) ∨ q = F.place l[i].1 := by
  rw [htake, hF] at h
  exact prefix_step hi h

theorem dispatch_pending {parent child : Dispatch.Occurrence}
    (h : Dispatch.PendingRefinement parent child) :
    parent.frame = child.frame ∧ parent.source.moves.take (parent.index.val+1) =
      child.source.moves.take (parent.index.val+1) := by
  unfold Dispatch.PendingRefinement at h
  unfold Dispatch.Occurrence.frame
  split at h
  next root phase c before root' phase' c' after hp hc =>
    obtain ⟨hr, hph, -, -, -, -, ht⟩ := h
    refine ⟨?_, ht⟩
    rw [hp, hc]
    subst hr
    show root.phaseFrame phase.val = root.phaseFrame phase'.val
    rw [hph]
  · exact h.elim

theorem fanBranch_first {parent child : Dispatch.Occurrence} (h : Dispatch.FanBranch parent child) :
    child.index.val = 0 := by
  unfold Dispatch.FanBranch at h
  split at h
  · exact h.2.1
  · exact h.elim

theorem outgoingJoin_first {parent : Dispatch.Occurrence} {child : Occurrence}
    (h : Dispatch.OutgoingJoin parent child) : child.index.val = 0 := by
  unfold Dispatch.OutgoingJoin at h
  split at h
  · exact h.2.2.2.2.1
  · exact h.elim

theorem outgoing_pending {parent child : Occurrence} (h : PendingRefinement parent child) :
    (parent.source.moves parent.frame.turn).take (parent.index.val+1) =
      (child.source.moves child.frame.turn).take (parent.index.val+1) := by
  unfold PendingRefinement at h
  split at h
  · exact h.2.2.2.2.2.2.2
  · exact h.elim

theorem dispatch_prior_step {before after : Dispatch.Occurrence}
    (h : Dispatch.SourceSuccessor before after) {q : Position 3}
    (hq : q ∈ (AuthSource.dispatch (code := code) (hcode := hcode) (hseed := hseed) after).prior) :
    q ∈ (AuthSource.dispatch (code := code) (hcode := hcode) (hseed := hseed) before).prior ∨
      q = before.position := by
  change q ∈ (after.source.moves.take after.index.val).map (fun m => after.frame.place m.1) at hq
  change q ∈ (before.source.moves.take before.index.val).map (fun m => before.frame.place m.1) ∨
    q = before.frame.place (before.source.moves[before.index.val]'before.index.isLt).1
  rcases h.graph with ⟨source, index, -⟩ | ⟨index, refine, -⟩ | ⟨-, -, first, -⟩ | ⟨branch⟩
  · refine pieces_step before.index.isLt index ?_ ?_ hq
    · rw [index, ← source]
    · unfold Dispatch.Occurrence.frame; rw [source]
  · obtain ⟨hF, htake⟩ := dispatch_pending refine
    exact pieces_step before.index.isLt index (index ▸ htake.symm) hF.symm hq
  · rw [first] at hq; exact (take_zero_map hq).elim
  · rw [fanBranch_first branch] at hq
    exact (take_zero_map hq).elim

theorem outgoing_prior_step {before after : Occurrence} (h : SourceSuccessor before after)
    {q : Position 3}
    (hq : q ∈ (AuthSource.outgoing (code := code) (hcode := hcode) (hseed := hseed) after).prior) :
    q ∈ (AuthSource.outgoing (code := code) (hcode := hcode) (hseed := hseed) before).prior ∨
      q = before.position := by
  change q ∈ ((after.source.moves after.frame.turn).take after.index.val).map
    (fun m => after.frame.place m.1) at hq
  change q ∈ ((before.source.moves before.frame.turn).take before.index.val).map
    (fun m => before.frame.place m.1) ∨
    q = before.frame.place ((before.source.moves before.frame.turn)[before.index.val]'
      before.index.isLt).1
  rcases h.graph with ⟨source, frame, index, -⟩ | ⟨frame, index, refine, -⟩ |
      ⟨-, -, -, first, -⟩ | ⟨-, -, first, -⟩
  · refine pieces_step before.index.isLt index ?_ frame.symm hq
    rw [index, ← source, ← frame]
  · exact pieces_step before.index.isLt index (index ▸ (outgoing_pending refine).symm)
      frame.symm hq
  · rw [first] at hq; exact (take_zero_map hq).elim
  · rw [first] at hq; exact (take_zero_map hq).elim

/-- **Prior step.** Along every source edge `s₀ → s`, a source-earlier cell of `s` is a
source-earlier cell of `s₀` or the cell of `s₀`. -/
theorem prior_step {ref : EntryRef} {s₀ s : AuthSource code hcode hseed}
    (h : AuthSourceEdge ref s₀ s) {q : Position 3} (hq : q ∈ s.prior) :
    q ∈ s₀.prior ∨ q = s₀.move.1 := by
  cases h with
  | receiver context before after edge => exact receiver_prior_step edge hq
  | receiverSelect context index after last word side parity frame column first =>
    change q ∈ (after.sourcePrefix.take after.slot.val).map Prod.fst at hq
    rw [first] at hq
    exact (take_zero_map hq).elim
  | selectStation before after oldChoice newChoice edge choice =>
    change q ∈ (after.sourcePrefix.take after.slot.val).map Prod.fst at hq
    change q ∈ (before.sourcePrefix.take before.slot.val).map Prod.fst ∨ q = before.position
    rcases edge with ⟨word, side, odd, frame, column, row, -, -, next⟩ | ⟨refinement, next⟩ |
      ⟨-, -, -, -, -, first, -, -, -⟩
    · rw [station_prior, next] at hq
      exact selPre_step' before side odd frame (congrArg (fun w => w.bits.length) word) column
        row hq
    · rw [next, ← refinement.2.2.2.2.2.2.2.2, station_full] at hq
      exact selPre_step before hq
    · rw [first] at hq
      exact (take_zero_map hq).elim
  | selectReset before after choice edge =>
    rw [return_prior] at hq
    exact (retPrior_nil edge.2.2.2.2.2.2.2.2.2.1 edge.2.2.2.2.2.2.2.2.2.2 hq).elim
  | selectReturn before after choice edge =>
    obtain ⟨word, side, odd, frame, column, -, -, -, -, hstep⟩ := edge
    rw [return_prior] at hq
    change q ∈ (AuthSource.selectReturn (code := code) (hcode := hcode) (hseed := hseed)
      before choice).prior ∨ q = before.position
    rw [return_prior]
    refine ret_prior_step before side odd frame (congrArg (fun w => w.bits.length) word) column
      ?_ hq
    rcases hstep with ⟨hx, hk⟩ | ⟨hb, ha, hlast, hk⟩
    · exact Or.inl ⟨hx, hk⟩
    · exact Or.inr ⟨hb, ha, hlast, hk⟩
  | selectDispatch before choice after root phase column trace piece body last word sender job
      version anchor side parity frame phaseZero columnZero first pending =>
    change q ∈ (after.source.moves.take after.index.val).map (fun m => after.frame.place m.1) at hq
    rw [first] at hq
    exact (take_zero_map hq).elim
  | dispatch before after edge => exact dispatch_prior_step edge hq
  | dispatchOutgoing before after edge =>
    change q ∈ ((after.source.moves after.frame.turn).take after.index.val).map
      (fun m => after.frame.place m.1) at hq
    rw [outgoingJoin_first edge.graph] at hq
    exact (take_zero_map hq).elim
  | outgoing before after edge => exact outgoing_prior_step edge hq
  | outgoingReceiver before context column index target last gate firstColumn first =>
    change q ∈ receiverPrior (hcode := hcode) (hseed := hseed) context (.q6 column index) at hq
    simp only [receiverPrior] at hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨d, hd, -⟩ := mem_q6_earlier context column hq
      omega
    · exact (cellsBefore_zero first hq).elim

section Tower

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end Tower

end

end Tile.Construction.Tower.BlockedOccupied



end

-- source: Tile.Construction.Select.Trace
section

set_option autoImplicit false

namespace Tile.Construction.Select.Trace

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- The written-prefix facts of one SELECT station edge. -/
theorem stationEdge_trace {before after : SelectStationRole}
    (edge : SelectStationEdge before after) :
    (after.slot.val = before.slot.val + 1 ∧
        before.trace.writtenPrefix = after.trace.writtenPrefix ∧
        (before.trace.row = after.trace.row ∨ before.choiceReached = false)) ∨
      (after.slot.val = 0 ∧
        after.trace.writtenPrefix = before.trace.writtenPrefix ++ [before.trace.row.bp]) :=
  match edge with
  | .serial _ _ _ _ _ _ _ row _ written next => Or.inl ⟨next, written, Or.inl row⟩
  | .pending _ _ refinement next =>
      Or.inl ⟨next, refinement.2.2.2.2.2.2.1, Or.inr refinement.2.2.2.2.2.2.2.1⟩
  | .nextColumn _ _ _ _ _ _ _ first _ _ written => Or.inr ⟨first, written⟩

/-- The read bit of a station is its word bit at its column. -/
theorem read_at {r : SelectStationRole} {w : List Bool} {c : Nat}
    (hw : r.word.bits = w) (hc : r.column.val = c) : w[c]? = some r.trace.row.b := by
  have key : ∀ (l : List Bool) (i : Fin l.length) (b : Bool), l[i.val]'i.isLt = b → l = w →
      i.val = c → w[c]? = some b := by
    intro l i b h hl hi
    subst hl; subst hi
    rw [List.getElem?_eq_getElem i.isLt, h]
  exact key r.word.bits r.column r.trace.row.b r.trace.read_eq.symm hw hc

/-- Two stations of one word at one column read the same bit. -/
theorem read_eq_of {r r' : SelectStationRole} (hw : r.word = r'.word)
    (hc : r.column.val = r'.column.val) : r.trace.row.b = r'.trace.row.b := by
  have h1 := read_at (r := r) (congrArg Tile.Construction.Passes.Out.OutgoingSource.WordVersion.bits
      hw) hc
  have h2 := read_at (r := r') rfl rfl
  rw [h2] at h1
  exact (Option.some.inj h1).symm

/-- An even read-zero station at slot `≥ 8` has reached its choice slot. -/
theorem choiceReached_of_eight (r : SelectStationRole) (hodd : r.odd = false)
    (hb : r.trace.row.b = false) (h8 : 8 ≤ r.slot.val) : r.choiceReached = true := by
  have key : ∀ (o b : Bool), o = false → b = false →
      (((Tile.Construction.Passes.Out.OutgoingSource.cbpData r.side o).slots b r.trace.row.bp).take
        (r.slot.val+1)).any (fun slot => decide (slot.2.2 =
            Tile.Construction.Select.Select.Mode.choice)) = true := by
    intro o b ho hb'
    subst ho; subst hb'
    have hget := Tile.Construction.Native.SelectClassifier.even_commit_getElem r.side r.trace.row.bp
    have h8' : (((Tile.Construction.Family.Select.evenData r.side).slots false r.trace.row.bp).take
        (r.slot.val+1))[8]? =
        some ((Tile.Construction.Select.Select.pos 0 (-1) 0,
          Tile.Construction.Native.SelectClassifier.commitKind r.side false r.trace.row.bp,
          Tile.Construction.Select.Select.Mode.choice) : Tile.Construction.Select.Select.Slot) := by
      rw [List.getElem?_take_of_lt (by omega)]
      exact hget
    apply List.any_eq_true.mpr
    exact ⟨_, List.mem_of_getElem? h8', by simp⟩
  unfold SelectStationRole.choiceReached
  exact key r.odd r.trace.row.b hodd hb

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- **Every earlier slot of the same column is an ancestor station with the same
written prefix**, and from slot 8 of an even read-zero row on, with the same row. -/
theorem slot_ancestor_trace (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (role : SelectStationRole)
      (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration child).source = .selectStation role choice →
      ∀ i ≤ role.slot.val,
      ∃ (anc : history.NonseedOccurrence) (role' : SelectStationRole)
        (choice' : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
        Anc raw anc child ∧ (ancestry.registration anc).source = .selectStation role' choice' ∧
        role'.column.val = role.column.val ∧ role'.slot.val = i ∧
        role'.word = role.word ∧ role'.side = role.side ∧ role'.odd = role.odd ∧
        role'.frame = role.frame ∧
        role'.trace.writtenPrefix = role.trace.writtenPrefix ∧
        (role.odd = false → role.trace.row.b = false → 8 ≤ i →
          role'.trace.row = role.trace.row) := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro role choice hsrc i hi
  by_cases heq : i = role.slot.val
  · exact ⟨child, role, choice, .refl, hsrc, rfl, heq.symm, rfl, rfl, rfl, rfl, rfl,
      fun _ _ _ => rfl⟩
  rcases ancestry.source_edge child with hinit | ⟨parent, href, hedge⟩
  · rw [hsrc] at hinit
    simp only [AuthSource.Initial] at hinit
  · have hpc : ParentOf raw parent child := href
    have hlt := parentOf_rank_lt hpc
    rw [hsrc] at hedge
    generalize hps : (ancestry.registration parent).source = ps at hedge
    cases hedge with
    | receiverSelect context index _ _ word side parity frame column first =>
        omega
    | selectStation before _ oldChoice _ edge =>
        rw [← hn] at ih
        obtain ⟨hw, hs, ho, hf, hstep⟩ := stationEdge_facts edge
        rcases stationEdge_trace edge with ⟨hslot, hwp, hrow⟩ | ⟨hslot, -⟩
        · have hcol : role.column.val = before.column.val := by
            rcases hstep with ⟨-, h⟩ | ⟨h, -⟩
            · exact h
            · omega
          obtain ⟨anc, r', c', hanc, hreg, hcol', hslot', hw', hs', ho', hf', hwp', hrow'⟩ :=
            ih _ hlt parent rfl before oldChoice hps i (by omega)
          refine ⟨anc, r', c', hanc.tail hpc, hreg, hcol'.trans hcol.symm, hslot',
            hw'.trans hw, hs'.trans hs, ho'.trans ho, hf'.trans hf, hwp'.trans hwp, ?_⟩
          intro hodd hb h8
          have hodd' : before.odd = false := ho.trans hodd
          have hb' : before.trace.row.b = false :=
            (read_eq_of hw hcol.symm).trans hb
          have hbr : before.trace.row = role.trace.row := by
            rcases hrow with h | h
            · exact h
            · have := choiceReached_of_eight before hodd' hb' (by omega)
              rw [h] at this
              cases this
          exact (hrow' hodd' hb' h8).trans hbr
        · omega

/-- **Every earlier column `c` has an ancestor station at its last slot whose
written bit is entry `c` of the descendant's written prefix.** -/
theorem column_ancestor_trace (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (role : SelectStationRole)
      (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration child).source = .selectStation role choice →
      ∀ c < role.column.val,
      ∃ (anc : history.NonseedOccurrence) (role' : SelectStationRole)
        (choice' : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
        Anc raw anc child ∧ (ancestry.registration anc).source = .selectStation role' choice' ∧
        role'.column.val = c ∧
        role'.slot.val + 1 = ((Tile.Construction.Passes.Out.OutgoingSource.cbpData role'.side
            role'.odd).slots
          role'.trace.row.b role'.trace.row.bp).length ∧
        role'.word = role.word ∧ role'.side = role.side ∧ role'.odd = role.odd ∧
        role'.frame = role.frame ∧
        role'.trace.writtenPrefix ++ [role'.trace.row.bp] <+: role.trace.writtenPrefix := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro role choice hsrc c hc
  obtain ⟨a0, r0, c0, hanc0, hreg0, hcol0, hslot0, hw0, hs0, ho0, hf0, hwp0, -⟩ :=
    slot_ancestor_trace ancestry child role choice hsrc 0 (Nat.zero_le _)
  have hle0 := anc_rank_le hanc0
  rcases ancestry.source_edge a0 with hinit | ⟨parent, href, hedge⟩
  · rw [hreg0] at hinit
    simp only [AuthSource.Initial] at hinit
  · have hpc : ParentOf raw parent a0 := href
    have hlt := parentOf_rank_lt hpc
    rw [hreg0] at hedge
    generalize hps : (ancestry.registration parent).source = ps at hedge
    cases hedge with
    | receiverSelect context index _ _ word side parity frame column first =>
        omega
    | selectStation before _ oldChoice _ edge =>
        obtain ⟨hw, hs, ho, hf, hstep⟩ := stationEdge_facts edge
        rcases stationEdge_trace edge with ⟨hslot, -, -⟩ | ⟨-, hwp⟩
        · omega
        · rcases hstep with ⟨hslot', -⟩ | ⟨-, hcol, hlast⟩
          · omega
          · have hpre : before.trace.writtenPrefix ++ [before.trace.row.bp] <+:
                role.trace.writtenPrefix := by
              rw [← hwp0, hwp]
            by_cases hcb : c = before.column.val
            · exact ⟨parent, before, oldChoice, (hanc0.head hpc), hps, hcb.symm, hlast,
                hw.trans hw0, hs.trans hs0, ho.trans ho0, hf.trans hf0, hpre⟩
            · rw [← hn] at ih
              obtain ⟨anc, r', c', hanc, hreg, hcol', hlast', hw', hs', ho', hf', hpre'⟩ :=
                ih _ (by omega) parent rfl before oldChoice hps c (by omega)
              exact ⟨anc, r', c', hanc.trans (hanc0.head hpc), hreg, hcol', hlast',
                hw'.trans (hw.trans hw0), hs'.trans (hs.trans hs0), ho'.trans (ho.trans ho0),
                hf'.trans (hf.trans hf0),
                hpre'.trans ((List.prefix_append _ _).trans hpre)⟩

/-- The written prefix of a station has its column's length. -/
theorem writtenPrefix_length (r : SelectStationRole) :
    r.trace.writtenPrefix.length = r.column.val := by
  rw [r.trace.path.length, List.length_take, Nat.min_eq_left (Nat.le_of_lt r.column.isLt)]

end

end Tile.Construction.Select.Trace



end

-- source: Tile.Construction.Tower.Ancestry
section

set_option autoImplicit false

namespace Tile.Construction.Tower.Ancestry

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Tower.KeptHistory Tile.Construction.Tower.BindingReindex

open Tile.Construction.Tower.DecorationReindex Tile.Construction.Tower.RecordReindex

open Tile.Construction.Tower.BirthChain

open Classical

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State} {history : SourceHistory code hcode hseed finish}

section Prefix

variable (raw : RawSkeleton history) (n : ℕ)

variable (T : Tower raw n)

theorem ancT_source (y : (K raw n).hist.NonseedOccurrence) :
    ((ancT raw n T).registration y).source =
      (T.1 ((K raw n).src y) ((K raw n).src_keep y)).source :=
  regT_source raw n T y

end Prefix

end

end Tile.Construction.Tower.Ancestry



end

-- source: Tile.Construction.Tower.Outputs
section

set_option autoImplicit false

namespace Tile.Construction.Tower.Outputs

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Transport.SenderPrime

open Tile.Construction.Tower.Ancestry Tile.Construction.Tower.BirthChain

open Tile.Construction.Select.PrefixEffect (EffectPath OutputPath namedTakeB)

open Classical

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Complete

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

end Complete

section Tower

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} (raw : RawSkeleton history) (n : ℕ)
  (T : Tower raw n)

/-- **`S2PriorInputAndTake`** (review the source analysis §5.2): at a SELECT return `final`
registered in the tower, the return is even, its word bits are a pristine row word, and a strictly
earlier TAKE station of the tower is registered with its own birth as choice, the same word, written prefix
plus written bit a prefix of `final.exit.output`, and the same side, parity and frame. -/
theorem selectReturnPriorB (p : history.NonseedOccurrence) (hp : history.rank p < n)
    (final : SelectReturnRole) (lastChoice : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (hs : (T.1 p hp).source = .selectReturn final lastChoice) :
    final.odd = false ∧
    (∃ (dig : Bool × Bool) (a : ℕ) (s : Fin 4) (_ha : 1 ≤ a ∧ a ≤ code.tiles.length),
      final.word.bits = Tile.Construction.Select.Payload.rowWord code hcode dig
        (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
            (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)
        a s) ∧
    ∃ (take : history.NonseedOccurrence) (role : SelectStationRole)
      (ht : history.rank take < n),
      history.rank take < history.rank p ∧
      (T.1 take ht).source = .selectStation role (some (.birth (history.rank take))) ∧
      role.IsTake ∧ role.word = final.word ∧
      role.trace.writtenPrefix ++ [role.trace.row.bp] <+: final.exit.output ∧
      role.side = final.side ∧ role.odd = final.odd ∧ role.frame = final.frame := by
  have hreg : ((ancT raw n T).registration ((K raw n).occ p hp)).source =
      .selectReturn final lastChoice := by
    rw [ancT_source, reg_congr raw n T ((K raw n).src_occ hp) _ hp]
    exact hs
  -- the receiver whose normalized word the return reads
  obtain ⟨src, context, index, -, hsrc, hwctx, -, hodd, -⟩ :=
    Tile.Construction.Select.Input.select_return_input (ancT raw n T) _ final lastChoice hreg
  have hinv := inv_all (Tile.Construction.Invariant.CleanRoot.chainFacts code hcode hseed)
      (ancT raw n T) src
  rw [hsrc] at hinv
  obtain ⟨-, -, -, dig, a, s, ha, hEnc, hsel, -⟩ := hinv
  have hbits : final.word.bits = Tile.Construction.Select.Payload.rowWord code hcode dig
      (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
          (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)
      a s := by
    rw [hwctx]; exact hsel
  have hEncF : Tile.Construction.Select.Payload.Encodes code hcode
      (Tile.Construction.Model.Scale.widths code.tiles.length).1
      final.word.bits a s := by
    rw [hwctx]
    exact Tile.Construction.Prefix.q6Run_head_encodes code hcode _ context.original.bits a s hEnc
  refine ⟨hodd, ⟨dig, a, s, ha, hbits⟩, ?_⟩
  -- the TAKE on the prefix history, returned to the tower
  obtain ⟨take', sr, -, hlt, hreg', htake, hw, hpre, hside, ho, hf⟩ :=
    return_take_prior (ancT raw n T) _ final lastChoice hreg hodd _ a s hEncF
  rw [ancT_source, rank_src raw n take'] at hreg'
  rw [rank_src raw n take', rank_src raw n ((K raw n).occ p hp), (K raw n).src_occ hp] at hlt
  exact ⟨(K raw n).src take', sr, (K raw n).src_keep take', hlt, hreg', htake, hw, hpre, hside,
    ho, hf⟩

end Tower

end

end Tile.Construction.Tower.Outputs



end

-- source: Tile.Construction.Passes.Cbp.MaterialStep
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.MaterialStep

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem stage_dispatch (r : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence) :
    stage (code := code) (hcode := hcode) (hseed := hseed) (.dispatch r) =
        some (dStage r.source) := by
  rcases r with ⟨ref, parent, source, index, choice, ce⟩
  cases source <;> rfl

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end

end Tile.Construction.Passes.Cbp.MaterialStep



end

-- source: Tile.Construction.Select.PhaseZeroParentCover
section

set_option autoImplicit false

namespace Tile.Construction.Select.PhaseZeroParentCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- The actual terminal SELECT return ends at the already proved native
return-head cell. This is the source-list calculation already used by
Tile.Construction.Tower.PredCell.select_dispatch_predCell, isolated from a later child. -/
theorem selectReturn_last_position (final : SelectReturnRole)
    (body : final.extra = false)
    (last : final.index.val + 1 = final.moves.length) :
    final.position = final.frame.place (Tile.Checker.TreeStock.pos (-1) 18 0) := by
  have hm : final.moves = final.exit.returnMoves := by
    unfold SelectReturnRole.moves
    exact if_neg (by simp [body])
  have hlast : (final.exit.returnMoves.getLast?).map Prod.fst =
      some (Tile.Checker.TreeStock.pos (-1) 18 0) := by
    unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.returnMoves
    rw [List.getLast?_map, ← Tile.Construction.Tower.PredCell.bodyM_last
        (final.word.bits.length - 1)]
    cases (Tile.Construction.Passes.Out.BtermLiftJ.bodyM
        (final.word.bits.length - 1)).getLast? <;> rfl
  have last' := last.trans (congrArg List.length hm)
  rw [Tile.Construction.Tower.PredCell.return_position]
  have e := Tile.Construction.Tower.PredCell.getElem_congr_list hm
    (i := final.index.val) (j := final.index.val) rfl
    final.index.isLt (by omega)
  refine (congrArg (fun x => final.frame.place x.1) e).trans ?_
  exact congrArg final.frame.place
    (Tile.Construction.Tower.PredCell.cell_of_last hlast final.index.val last')

/-- The phase-zero entry-parent site is the actual preceding SELECT
return cell: the root frame is shifted upward by 17. -/
theorem selectReturn_phaseZero_parent_position
    (root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root)
    (phase : Fin (root.content.n + 1)) (zero : phase.val = 0)
    (final : SelectReturnRole) (frame : final.frame = root.frame)
    (body : final.extra = false)
    (last : final.index.val + 1 = final.moves.length) :
    final.position =
      (root.phaseFrame phase.val).place (Tile.Checker.TreeStock.pos (-1) 1 0) := by
  rw [selectReturn_last_position final body last]
  rw [zero, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.phaseFrame,
    Tile.Construction.Tower.PredCell.shift_place, ← frame]
  congr 1
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos]

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- A genuine SourceCover of the phase-zero .parent need. Both dependencies
are the same terminal return actually registered in prev. No future SELECT
completion, replacement source, or assumed material cover is used. -/
theorem phaseZero_parent_cover {c : history.NonseedOccurrence}
    (prev : Prior history c) (root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root)
    (phase : Fin (root.content.n + 1)) (zero : phase.val = 0)
    (binding : SelectedRootBindingPrior prev root) :
    Nonempty (SourceCover prev (.dispatch root (.cbp phase))
      ⟨.parent,
        (root.phaseFrame phase.val).place (Tile.Checker.TreeStock.pos (-1) 1 0)⟩) := by
  obtain ⟨selected, terminal, role, final, choice, hs, ht,
    selectedRef, selectedSource, terminalSource, take, word, writtenPrefixProof,
    output, body, last, owner, side, parity, frame,
    finalSide, finalParity, finalFrame⟩ := binding
  have finalOwner : final.word.sender = root.word.sender := by
    rw [← word]
    exact owner
  have seen : SeenBefore prev
      (AuthSource.selectReturn (code := code) (hcode := hcode) (hseed := hseed)
        final choice) :=
    ⟨terminal, ht, terminalSource⟩
  let recipe : Recipe code hcode hseed (.dispatch root (.cbp phase))
      ⟨.parent,
        (root.phaseFrame phase.val).place (Tile.Checker.TreeStock.pos (-1) 1 0)⟩ :=
    .selectPhaseZero root phase _ zero final choice
      (.selectReturn final choice) ⟨rfl, rfl, rfl, rfl⟩
      output finalOwner finalSide finalParity finalFrame body last
      (selectReturn_phaseZero_parent_position root phase zero final finalFrame body last)
  refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
  · intro s hs
    change some (AuthSource.selectReturn final choice) = some s at hs
    cases hs
    exact seen
  · intro s hs
    change s ∈ [AuthSource.selectReturn final choice] at hs
    have heq := List.mem_singleton.mp hs
    subst s
    exact seen

/-- A parent-tagged member of the existing strip is its literal parent
need. The read/exit pairs and cap/stop entries cannot have that tag. -/
theorem strip_parent_eq (word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion)
    (frame : Tile.Construction.Passes.Out.OutgoingSource.NativeFrame) {need : Need}
    (member : need ∈ strip word frame) (kind : need.kind = .parent) :
    need = ⟨.parent, frame.place (Tile.Checker.TreeStock.pos (-1) 1 0)⟩ := by
  unfold strip at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨column, _, atColumn⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atColumn
    rcases atColumn with rfl | rfl <;> cases kind
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · cases kind
    · cases kind
    · rfl

/-- The actual .parent branch for every index of the phase-zero entry
needs, in the precise SourceCover form requested by EntryRecipeCover. -/
theorem phaseZero_parent_branch {c : history.NonseedOccurrence}
    (prev : Prior history c) (root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root)
    (phase : Fin (root.content.n + 1)) (zero : phase.val = 0)
    (binding : SelectedRootBindingPrior prev root)
    (i : Fin (needs hcode hseed (.dispatch root (.cbp phase))).length)
    (kind : ((needs hcode hseed (.dispatch root (.cbp phase))).get i).kind = .parent) :
    Nonempty (SourceCover prev (.dispatch root (.cbp phase))
      ((needs hcode hseed (.dispatch root (.cbp phase))).get i)) := by
  have member : (needs hcode hseed (.dispatch root (.cbp phase))).get i ∈
      needs hcode hseed (.dispatch root (.cbp phase)) :=
    List.mem_iff_get.mpr ⟨i, rfl⟩
  have inStrip : (needs hcode hseed (.dispatch root (.cbp phase))).get i ∈
      strip (root.phaseWord phase.val) (root.phaseFrame phase.val) := by
    simpa only [needs] using member
  rw [strip_parent_eq _ _ inStrip kind]
  exact phaseZero_parent_cover prev root phase zero binding

end

end Tile.Construction.Select.PhaseZeroParentCover



end

-- source: Tile.Construction.Select.PhaseZeroReadCover
section

set_option autoImplicit false

namespace Tile.Construction.Select.PhaseZeroReadCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.Ancestry

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

theorem completed_column_last_station (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (final : SelectReturnRole) (choice : EntryRef),
      (ancestry.registration child).source = .selectReturn final choice →
      ∃ (a : history.NonseedOccurrence) (r : SelectStationRole)
        (choice' : Option EntryRef),
        Anc raw a child ∧ history.rank a < history.rank child ∧
        (ancestry.registration a).source = .selectStation r choice' ∧
        r.word = final.word ∧ r.side = final.side ∧ r.odd = final.odd ∧
        r.frame = final.frame ∧ r.column.val = final.exit.column.val ∧
        r.trace.row = final.exit.trace.row ∧
        r.slot.val + 1 = ((Tile.Construction.Passes.Out.OutgoingSource.cbpData r.side r.odd).slots
          r.trace.row.b r.trace.row.bp).length ∧
        r.trace.writtenPrefix = final.exit.trace.writtenPrefix := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
    intro final choice hsrc
    rcases ancestry.source_edge child with hinit | ⟨parent, href, edge⟩
    · rw [hsrc] at hinit
      simp only [AuthSource.Initial] at hinit
    · have hpc : ParentOf raw parent child := href
      have hlt := parentOf_rank_lt hpc
      have hltN : history.rank parent < n := hn ▸ hlt
      rw [hsrc] at edge
      generalize hps : (ancestry.registration parent).source = ps at edge
      cases edge with
      | selectReset before after oldChoice edge =>
        obtain ⟨hw, hs, ho, hf, hcol, hrow, -, hwp, hlast, -, -⟩ := edge
        exact ⟨parent, before, _, Relation.ReflTransGen.single hpc, hltN, hps,
          hw, hs, ho, hf, hcol, hrow, hlast, hwp⟩
      | selectReturn before after oldChoice edge =>
        rw [← hn] at ih
        obtain ⟨hw, hs, ho, hf, hcol, hrow, -, -, hwp, -⟩ := edge
        obtain ⟨a, r, choice', hanc, halt, hreg, hw', hs', ho', hf', hcol',
          hrow', hlast, hwp'⟩ := ih _ hlt parent rfl before choice hps
        exact ⟨a, r, choice', hanc.tail hpc, lt_trans halt hltN, hreg,
          hw'.trans hw, hs'.trans hs, ho'.trans ho, hf'.trans hf,
          hcol'.trans hcol, hrow'.trans hrow, hlast, hwp'.trans hwp⟩

/-- Every input/output column of an actual SELECT return has an actual
completed station ancestor. Its chosen output prefix agrees with the return;
no source-row equality across pending refinements is asserted. -/
theorem completed_column (ancestry : AuthenticatedAncestry raw)
    (terminal : history.NonseedOccurrence) (final : SelectReturnRole) (choice : EntryRef)
    (hsrc : (ancestry.registration terminal).source = .selectReturn final choice)
    (column : Nat) (hcolumn : column < final.word.bits.length) :
    ∃ (a : history.NonseedOccurrence) (r : SelectStationRole)
      (choice' : Option EntryRef),
      Anc raw a terminal ∧ history.rank a < history.rank terminal ∧
      (ancestry.registration a).source = .selectStation r choice' ∧
      r.word = final.word ∧ r.side = final.side ∧ r.odd = final.odd ∧
      r.frame = final.frame ∧ r.column.val = column ∧
      r.slot.val + 1 = ((Tile.Construction.Passes.Out.OutgoingSource.cbpData r.side r.odd).slots
        r.trace.row.b r.trace.row.bp).length ∧
      r.trace.writtenPrefix ++ [r.trace.row.bp] <+: final.exit.output := by
  obtain ⟨last, lastRole, lastChoice, hlastAnc, hlastRank, hlastSource,
    hword, hside, hodd, hframe, hlastColumn, hrow, hlastSlot, hwritten⟩ :=
    completed_column_last_station ancestry terminal final choice hsrc
  have hbound : column ≤ lastRole.column.val := by
    have hfinal := final.exit.final
    omega
  have hlastOutput :
      lastRole.trace.writtenPrefix ++ [lastRole.trace.row.bp] = final.exit.output := by
    change lastRole.trace.writtenPrefix ++ [lastRole.trace.row.bp] =
      final.exit.trace.writtenPrefix ++ [final.exit.trace.row.bp]
    rw [hwritten, hrow]
  by_cases heq : column = lastRole.column.val
  · refine ⟨last, lastRole, lastChoice, hlastAnc, hlastRank, hlastSource,
      hword, hside, hodd, hframe, heq.symm, hlastSlot, ?_⟩
    rw [hlastOutput]
  · obtain ⟨a, role, oldChoice, hanc, hreg, hcol, hslot, hw, hs, ho, hf, hprefix⟩ :=
      Tile.Construction.Select.Trace.column_ancestor_trace ancestry last lastRole lastChoice
        hlastSource column (by omega)
    have hbase : lastRole.trace.writtenPrefix <+: final.exit.output := by
      rw [← hlastOutput]
      exact List.prefix_append _ _
    exact ⟨a, role, oldChoice, hanc.trans hlastAnc,
      lt_of_le_of_lt (anc_rank_le hanc) hlastRank, hreg,
      hw.trans hword, hs.trans hside, ho.trans hodd, hf.trans hframe,
      hcol, hslot, hprefix.trans hbase⟩

/-- Every column is supplied by a literal source of the original tower,
strictly earlier than the registered terminal return. Complete ancestry is
derived on the kept history, rather than added as an input hypothesis. -/
theorem completed_columnB {N : Nat} (T : Tower raw N)
    (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N)
    (final : SelectReturnRole) (choice : EntryRef)
    (hsrc : (T.1 terminal ht).source = .selectReturn final choice)
    (column : Nat) (hcolumn : column < final.word.bits.length) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
      (r : SelectStationRole) (choice' : Option EntryRef),
      history.rank a < history.rank terminal ∧
      (T.1 a ha).source = .selectStation r choice' ∧
      r.word = final.word ∧ r.side = final.side ∧ r.odd = final.odd ∧
      r.frame = final.frame ∧ r.column.val = column ∧
      r.slot.val + 1 = ((Tile.Construction.Passes.Out.OutgoingSource.cbpData r.side r.odd).slots
        r.trace.row.b r.trace.row.bp).length ∧
      r.trace.writtenPrefix ++ [r.trace.row.bp] <+: final.exit.output := by
  have hreg : ((ancT raw N T).registration ((K raw N).occ terminal ht)).source =
      .selectReturn final choice := by
    rw [ancT_source, reg_congr raw N T ((K raw N).src_occ ht) _ ht]
    exact hsrc
  obtain ⟨a, r, choice', -, hlt, hreg', hw, hs, ho, hf, hcol, hlast, hprefix⟩ :=
    completed_column (ancT raw N T) _ final choice hreg column hcolumn
  rw [ancT_source] at hreg'
  rw [rank_src raw N a, rank_src raw N ((K raw N).occ terminal ht),
    (K raw N).src_occ ht] at hlt
  exact ⟨(K raw N).src a, (K raw N).src_keep a, r, choice', hlt, hreg',
    hw, hs, ho, hf, hcol, hlast, hprefix⟩

end

end Tile.Construction.Select.PhaseZeroReadCover

namespace Tile.Construction.Select.PhaseZeroReadCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Tower.BlockedOccupied

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- A prior cell of an actual SELECT station has an actual earlier
station writer with the same input word, side, parity, and frame.
Pending refinements are handled by the existing physical-prefix prior_step,
so no equality of old and final option rows is asserted. -/
theorem station_prior_writer {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) :
    ∀ (k : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N),
      history.rank p = k →
      ∀ (role : SelectStationRole) (choice : Option EntryRef),
        (T.1 p hp).source = .selectStation role choice →
        ∀ q ∈ (AuthSource.selectStation (code := code) (hcode := hcode)
            (hseed := hseed) role choice).prior,
          ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
            (r : SelectStationRole) (choice' : Option EntryRef),
            history.rank a < history.rank p ∧
            (T.1 a ha).source = .selectStation r choice' ∧
            r.word = role.word ∧ r.side = role.side ∧
            r.odd = role.odd ∧ r.frame = role.frame ∧ r.position = q := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p hp hk role choice hsrc q hq
    obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 p hp
    cases href : (raw.parent p).atom.ref with
    | seed seedPosition =>
      have hinit := hseedC seedPosition href
      rw [hsrc] at hinit
      simp only [AuthSource.Initial] at hinit
    | birth m =>
      obtain ⟨parent, hpp, -, edge⟩ := hbirthC m href
      have hparent : history.rank parent < N := lt_trans hpp hp
      change AuthSourceEdge (.birth (history.rank p))
        (T.1 parent hparent).source (T.1 p hp).source at edge
      have hq' : q ∈ (T.1 p hp).source.prior := by rw [hsrc]; exact hq
      have hstep := prior_step edge hq'
      rw [hsrc] at edge
      generalize hps : (T.1 parent hparent).source = ps at edge
      cases edge with
      | receiverSelect context index after last word side parity frame column first =>
        change q ∈ (role.sourcePrefix.take role.slot.val).map Prod.fst at hq
        rw [first] at hq
        exact (take_zero_map hq).elim
      | selectStation before after oldChoice newChoice edge choiceLink =>
        obtain ⟨hw, hs, ho, hf, -⟩ := Tile.Construction.Invariant.SourceAncestry.stationEdge_facts
            edge
        rw [hps] at hstep
        rcases hstep with hprior | hsite
        · obtain ⟨a, ha, r, choice', hlt, hreg, hw', hs', ho', hf', hposition⟩ :=
            ih (history.rank parent) (hk ▸ hpp) parent hparent rfl
              before oldChoice hps q hprior
          exact ⟨a, ha, r, choice', lt_trans hlt hpp, hreg,
            hw'.trans hw, hs'.trans hs, ho'.trans ho, hf'.trans hf, hposition⟩
        · exact ⟨parent, hparent, before, oldChoice, hpp, hps,
            hw, hs, ho, hf, hsite.symm⟩

/-- Every source-list point of an actual completed station has an actual
registered writer no later than that station. The current slot is retained
as a separate case, so no unproved endpoint separation is required. -/
theorem completed_station_writer {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (role : SelectStationRole) (choice : Option EntryRef)
    (hsrc : (T.1 p hp).source = .selectStation role choice)
    (last : role.slot.val + 1 = ((Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side
        role.odd).slots
      role.trace.row.b role.trace.row.bp).length)
    (q : Position 3)
    (listed : q ∈ ((Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side role.odd).slots
      role.trace.row.b role.trace.row.bp).map (fun x => role.frame.place
        (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin role.side
            role.odd
          role.word.bits.length role.column.val) x.1))) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
      (r : SelectStationRole) (choice' : Option EntryRef),
      history.rank a ≤ history.rank p ∧
      (T.1 a ha).source = .selectStation r choice' ∧
      r.word = role.word ∧ r.side = role.side ∧ r.odd = role.odd ∧
      r.frame = role.frame ∧ r.position = q := by
  have hprefix : q ∈ selPre role.side role.odd role.frame role.word.bits.length
      role.column.val role.trace.row (role.slot.val + 1) := by
    unfold selPre
    rw [last, List.take_length]
    exact listed
  rcases selPre_step role hprefix with hprior | hcurrent
  · obtain ⟨a, ha, r, choice', hlt, hreg, hw, hs, ho, hf, hsite⟩ :=
      station_prior_writer T (history.rank p) p hp rfl role choice hsrc q hprior
    exact ⟨a, ha, r, choice', hlt.le, hreg, hw, hs, ho, hf, hsite⟩
  · exact ⟨p, hp, role, choice, le_rfl, hsrc, rfl, rfl, rfl, rfl, hcurrent.symm⟩

/-- An actual completed station from the final SELECT run supplies the
precise earlier SelectorWriter interface at any of its listed sites. -/
theorem completed_station_selectorWriter {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (role : SelectStationRole) (choice : Option EntryRef)
    (hsrc : ((prevOf T c hc) p hp).source = .selectStation role choice)
    (final : SelectReturnRole)
    (hw : role.word = final.word) (hs : role.side = final.side)
    (ho : role.odd = final.odd) (hf : role.frame = final.frame)
    (last : role.slot.val + 1 = ((Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side
        role.odd).slots
      role.trace.row.b role.trace.row.bp).length)
    (q : Position 3)
    (listed : q ∈ ((Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side role.odd).slots
      role.trace.row.b role.trace.row.bp).map (fun x => role.frame.place
        (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin role.side
            role.odd
          role.word.bits.length role.column.val) x.1))) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c),
      SelectorWriter final ((prevOf T c hc) a ha).source ∧
      ((prevOf T c hc) a ha).source.move.1 = q := by
  obtain ⟨a, haN, r, choice', hap, hreg, hw', hs', ho', hf', hsite⟩ :=
    completed_station_writer T p (hc ▸ hp) role choice hsrc last q listed
  have ha : history.rank a < history.rank c := lt_of_le_of_lt hap hp
  refine ⟨a, ha, ?_, ?_⟩
  · change SelectorWriter final (T.1 a (hc ▸ ha)).source
    rw [hreg]
    exact ⟨hw'.trans hw, hs'.trans hs, ho'.trans ho, hf'.trans hf⟩
  · change (T.1 a (hc ▸ ha)).source.move.1 = q
    rw [hreg]
    exact hsite

end

end Tile.Construction.Select.PhaseZeroReadCover

namespace Tile.Construction.Select.PhaseZeroReadCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Select.Trace

noncomputable section

/-- The SELECT output has exactly one written bit for each input column. -/
theorem select_output_length (final : SelectReturnRole) :
    final.exit.output.length = final.word.bits.length := by
  have hp : final.exit.trace.writtenPrefix.length = final.exit.column.val := by
    rw [final.exit.trace.path.length, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt final.exit.column.isLt)]
  change (final.exit.trace.writtenPrefix ++ [final.exit.trace.row.bp]).length = _
  rw [List.length_append, List.length_singleton, hp]
  exact final.exit.final

/-- Root.word_eq makes the first dispatch word the selected output word. -/
theorem phaseZero_readWord_bits (root : Dispatch.Root)
    (phase : Fin (root.content.n + 1)) (zero : phase.val = 0) :
    (root.phaseWord phase.val).bits = root.word.bits := by
  rw [zero]
  exact root.word_eq.symm

/-- A completed column's inherited written prefix fixes its output bit.
This is the exact prefix statement supplied by column_ancestor_trace. -/
theorem written_of_output_prefix (role : SelectStationRole) (final : SelectReturnRole)
    (hpre : role.trace.writtenPrefix ++ [role.trace.row.bp] <+: final.exit.output) :
    final.exit.output[role.column.val]? = some role.trace.row.bp := by
  obtain ⟨tail, ht⟩ := hpre
  rw [← ht, List.getElem?_append_left (by simp [writtenPrefix_length]),
    List.getElem?_append_right (le_of_eq (writtenPrefix_length role)),
    writtenPrefix_length, Nat.sub_self]
  rfl

/-- The actual phase-zero word reads the bit written by its completed
SELECT column, with no choice-row equality needed at the earlier store slot. -/
theorem phaseZero_read_bit (root : Dispatch.Root)
    (phase : Fin (root.content.n + 1)) (zero : phase.val = 0)
    (final : SelectReturnRole) (output : root.word.bits = final.exit.output)
    (role : SelectStationRole)
    (hpre : role.trace.writtenPrefix ++ [role.trace.row.bp] <+: final.exit.output) :
    (root.phaseWord phase.val).bits[role.column.val]? = some role.trace.row.bp := by
  rw [phaseZero_readWord_bits root phase zero, output]
  exact written_of_output_prefix role final hpre

/-- Source-frame identity at every side and parity: shifting the next
read guard by 17 gives the preceding station's written-bit store coordinate.
The common suffix-indexed origin is used directly, without guessing a pitch. -/
theorem phaseZero_read_position (root : Dispatch.Root)
    (phase : Fin (root.content.n + 1)) (zero : phase.val = 0)
    (final : SelectReturnRole) (output : root.word.bits = final.exit.output)
    (role : SelectStationRole) (word : role.word = final.word)
    (frame : role.frame = root.frame) :
    role.frame.place (Position.translate
        (cbpStationOrigin role.side role.odd role.word.bits.length role.column.val)
        (Tile.Checker.TreeStock.pos 2 (if role.trace.row.bp then 17 else 19) 0)) =
      (root.phaseFrame phase.val).place (Position.translate
        (columnOrigin (root.phaseWord phase.val).bits.length role.column.val)
        (Tile.Construction.Passes.Delay.Driver.readGuard role.trace.row.bp)) := by
  have hlen : (root.phaseWord phase.val).bits.length = role.word.bits.length := by
    rw [phaseZero_readWord_bits root phase zero, output, select_output_length final, word]
  rw [cbpStationOrigin_eq, hlen,
    (show root.phaseFrame phase.val = root.phaseFrame 0 from congrArg root.phaseFrame zero),
    Dispatch.Root.phaseFrame, Tile.Construction.Tower.PredCell.shift_place, frame]
  change root.frame.place (Position.translate
      (columnOrigin role.word.bits.length role.column.val)
      (Tile.Checker.TreeStock.pos 2 (if role.trace.row.bp then 17 else 19) 0)) =
    root.frame.place (Tile.Checker.TreeStock.pos 0 17 0 + Position.translate
      (columnOrigin role.word.bits.length role.column.val)
      (if role.trace.row.bp then Tile.Checker.TreeStock.pos 2 0 0
        else Tile.Checker.TreeStock.pos 2 2 0))
  congr 1
  cases role.trace.row.bp <;>
    funext axis <;>
    fin_cases axis <;>
    simp [Position.translate, Tile.Checker.TreeStock.pos,
      Matrix.vecHead, Matrix.vecTail] <;> omega

end

end Tile.Construction.Select.PhaseZeroReadCover

namespace Tile.Construction.Select.PhaseZeroReadCover

open Tile.ATAM Tile.Geometry

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Out.OutgoingSource

open Tile.Checker.TreeStock (pos)

/-- The existing even SELECT source stores its written bit at this one
literal source ordinal. Only List.getElem? and the coordinate projection
reduce; transition rows, tile faces, and inventories are never traversed. -/
theorem even_store_get (side : Fin 4) (read written : Bool) :
    (((Tile.Construction.Family.Select.evenData side).slots read written)[34 -
      (if read then 4 else 0) - (if written then 2 else 0)]?).map Prod.fst =
      some (pos 2 (if written then 17 else 19) 0) := by
  fin_cases side <;> cases read <;> cases written <;> rfl

/-- Source membership extracted from that single actual list entry. -/
theorem even_store_mem (side : Fin 4) (read written : Bool) :
    ∃ slot ∈ (Tile.Construction.Family.Select.evenData side).slots read written,
      slot.1 = pos 2 (if written then 17 else 19) 0 := by
  have h := even_store_get side read written
  cases hslot : ((Tile.Construction.Family.Select.evenData side).slots read written)[34 -
      (if read then 4 else 0) - (if written then 2 else 0)]? with
  | none =>
    rw [hslot] at h
    cases h
  | some slot =>
    refine ⟨slot, List.mem_of_getElem? hslot, ?_⟩
    rw [hslot] at h
    exact Option.some.inj h

/-- The reached even SELECT station's source list contains its write site.
The parity fact is supplied by the existing actual-history SELECT input
theorem, rather than imposed on SourceRegistration or EntryRecipeCover. -/
theorem station_store_mem (role : SelectStationRole) (even : role.odd = false) :
    ∃ slot ∈ (cbpData role.side role.odd).slots role.trace.row.b role.trace.row.bp,
      slot.1 = pos 2 (if role.trace.row.bp then 17 else 19) 0 := by
  have hdata : cbpData role.side role.odd = Tile.Construction.Family.Select.evenData role.side := by
    simp [cbpData, even]
  rw [hdata]
  exact even_store_mem role.side role.trace.row.b role.trace.row.bp

/-- Map the literal slot through its own actual station origin and frame. -/
theorem station_store_site_mem (role : SelectStationRole) (even : role.odd = false) :
    role.frame.place (Position.translate
        (cbpStationOrigin role.side role.odd role.word.bits.length role.column.val)
        (pos 2 (if role.trace.row.bp then 17 else 19) 0)) ∈
      ((cbpData role.side role.odd).slots role.trace.row.b role.trace.row.bp).map
        (fun slot => role.frame.place (Position.translate
          (cbpStationOrigin role.side role.odd role.word.bits.length role.column.val) slot.1)) := by
  obtain ⟨slot, member, site⟩ := station_store_mem role even
  exact List.mem_map.mpr ⟨slot, member, congrArg
    (fun q => role.frame.place (Position.translate
      (cbpStationOrigin role.side role.odd role.word.bits.length role.column.val) q)) site⟩

end Tile.Construction.Select.PhaseZeroReadCover

namespace Tile.Construction.Select.PhaseZeroReadCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Every actual phase-zero read need is written by a literal earlier
registered SELECT station with the required output bit and exact site.
The completed columns, even parity, and source-slot membership are derived,
not supplied as additional hypotheses of the cover. -/
theorem phaseZero_read_covers {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (zero : phase.val = 0)
    (binding : SelectedRootBindingPrior (prevOf T c hc) root) :
    ∀ column : Fin (root.phaseWord phase.val).bits.length,
      Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.cbp phase))
        ⟨.read column.val ((root.phaseWord phase.val).bits.get column),
          (root.phaseFrame phase.val).place
            (Position.translate (columnOrigin (root.phaseWord phase.val).bits.length column.val)
              (Tile.Construction.Passes.Delay.Driver.readGuard ((root.phaseWord phase.val).bits.get
                  column)))⟩) := by
  obtain ⟨selected, terminal, selectedRole, final, choice, hs, ht,
    selectedRef, selectedSource, terminalSource, take, word, writtenPrefixProof,
    output, body, last, owner, side, parity, frame,
    finalSide, finalParity, finalFrame⟩ := binding
  have finalOwner : final.word.sender = root.word.sender := by
    rw [← word]
    exact owner
  have finalEven : final.odd = false :=
    (Tile.Construction.Tower.Outputs.selectReturnPriorB raw N T terminal (hc ▸ ht)
      final choice terminalSource).1
  have lengthEq : (root.phaseWord phase.val).bits.length = final.word.bits.length := by
    rw [phaseZero_readWord_bits root phase zero, output, select_output_length]
  intro column
  have hcolumn : column.val < final.word.bits.length := by
    rw [← lengthEq]
    exact column.isLt
  obtain ⟨completed, hpN, role, stationChoice, beforeTerminal, stationSource,
    sameWord, sameSide, sameParity, sameFrame, sameColumn, lastSlot, outputPrefix⟩ :=
    completed_columnB T terminal (hc ▸ ht) final choice terminalSource column.val hcolumn
  have hp : history.rank completed < history.rank c := lt_trans beforeTerminal ht
  have even : role.odd = false := sameParity.trans finalEven
  have rootFrame : role.frame = root.frame := sameFrame.trans finalFrame
  have bitLookup := phaseZero_read_bit root phase zero final output role outputPrefix
  rw [sameColumn, List.getElem?_eq_getElem column.isLt] at bitLookup
  have bit : (root.phaseWord phase.val).bits.get column = role.trace.row.bp :=
    Option.some.inj bitLookup
  let q := role.frame.place (Position.translate
    (cbpStationOrigin role.side role.odd role.word.bits.length role.column.val)
    (pos 2 (if role.trace.row.bp then 17 else 19) 0))
  obtain ⟨a, ha, allowed, writerSite⟩ :=
    completed_station_selectorWriter T c hc completed hp role stationChoice stationSource
      final sameWord sameSide sameParity sameFrame lastSlot q
      (station_store_site_mem role even)
  let need : Need :=
    ⟨.read column.val ((root.phaseWord phase.val).bits.get column),
      (root.phaseFrame phase.val).place
        (Position.translate (columnOrigin (root.phaseWord phase.val).bits.length column.val)
          (Tile.Construction.Passes.Delay.Driver.readGuard ((root.phaseWord phase.val).bits.get
              column)))⟩
  have site : q = need.position := by
    change role.frame.place (Position.translate
        (cbpStationOrigin role.side role.odd role.word.bits.length role.column.val)
        (pos 2 (if role.trace.row.bp then 17 else 19) 0)) = _
    rw [phaseZero_read_position root phase zero final output role sameWord rootFrame]
    change (root.phaseFrame phase.val).place
        (Position.translate (columnOrigin (root.phaseWord phase.val).bits.length role.column.val)
          (Tile.Construction.Passes.Delay.Driver.readGuard role.trace.row.bp)) =
      (root.phaseFrame phase.val).place
        (Position.translate (columnOrigin (root.phaseWord phase.val).bits.length column.val)
          (Tile.Construction.Passes.Delay.Driver.readGuard ((root.phaseWord phase.val).bits.get
              column)))
    rw [sameColumn, bit]
  let writer := ((prevOf T c hc) a ha).source
  let recipe : Recipe code hcode hseed (.dispatch root (.cbp phase)) need :=
    .selectPhaseZero root phase need zero final choice writer allowed
      output finalOwner finalSide finalParity finalFrame body last (writerSite.trans site)
  change Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.cbp phase)) need)
  refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
  · intro s hwriter
    change some writer = some s at hwriter
    cases hwriter
    exact ⟨a, ha, rfl⟩
  · intro s haux
    change s ∈ [AuthSource.selectReturn final choice] at haux
    have heq := List.mem_singleton.mp haux
    subst s
    exact ⟨terminal, ht, terminalSource⟩

/-- The read cases of the existing strip, with no replacement need list. -/
theorem phaseZero_read_mem_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (zero : phase.val = 0)
    (binding : SelectedRootBindingPrior (prevOf T c hc) root)
    (need : Need) (member : need ∈ needs hcode hseed (.dispatch root (.cbp phase)))
    (kind : match need.kind with | .read _ _ => True | _ => False) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.cbp phase)) need) := by
  have covers := phaseZero_read_covers T c hc root phase zero binding
  simp only [needs, strip] at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨column, _, atColumn⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atColumn
    rcases atColumn with rfl | rfl
    · exact covers column
    · exact kind.elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> exact kind.elim

/-- Exact indexed read branch consumed by EntryRecipeCover. -/
theorem phaseZero_read_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (zero : phase.val = 0)
    (binding : SelectedRootBindingPrior (prevOf T c hc) root)
    (i : Fin (needs hcode hseed (.dispatch root (.cbp phase))).length)
    (kind : match ((needs hcode hseed (.dispatch root (.cbp phase))).get i).kind with
      | .read _ _ => True | _ => False) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.cbp phase))
      ((needs hcode hseed (.dispatch root (.cbp phase))).get i)) := by
  exact phaseZero_read_mem_cover T c hc root phase zero binding _
    (List.mem_iff_get.mpr ⟨i, rfl⟩) kind

end

end Tile.Construction.Select.PhaseZeroReadCover



end

-- source: Tile.Construction.Select.PhaseZeroReturnCover
section

set_option autoImplicit false

namespace Tile.Construction.Select.PhaseZeroReturnCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Tower.BlockedOccupied

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Every nonterminal cell of a completed return list is in that actual
return's existing source-prior cut. This is only finite list membership. -/
theorem completed_return_prior_of_mem (final : SelectReturnRole) (choice : EntryRef)
    (last : final.index.val + 1 = final.moves.length) (q : Position 3)
    (listed : q ∈ final.moves.map (fun m => final.frame.place m.1))
    (different : q ≠ final.position) :
    q ∈ (AuthSource.selectReturn (code := code) (hcode := hcode)
      (hseed := hseed) final choice).prior := by
  have ht : final.moves.take (final.index.val + 1) = final.moves := by
    rw [last, List.take_length]
  have writtenPrefixProof : q ∈ (final.moves.take (final.index.val + 1)).map
      (fun m => final.frame.place m.1) := by
    rw [ht]
    exact listed
  rcases prefix_step final.index.isLt writtenPrefixProof with hprior | hcurrent
  · change q ∈ (if final.extra then [] else final.exit.extraMoves.map
        (fun m => final.frame.place m.1)) ++
        (final.moves.take final.index.val).map (fun m => final.frame.place m.1)
    exact List.mem_append_right _ hprior
  · exact (different
      (hcurrent.trans (Tile.Construction.Tower.PredCell.return_position final).symm)).elim

/-- A physical prior cell of a registered SELECT return is written by an
actual strictly earlier registered SELECT return of the same source run.
The conclusion keeps the literal tower source, not just an occupied site. -/
theorem return_prior_writer {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) :
    ∀ (k : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N),
      history.rank p = k →
      ∀ (final : SelectReturnRole) (choice : EntryRef),
        (T.1 p hp).source = .selectReturn final choice →
        ∀ q ∈ (AuthSource.selectReturn (code := code) (hcode := hcode)
            (hseed := hseed) final choice).prior,
          ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
            (r : SelectReturnRole) (choice' : EntryRef),
            history.rank a < history.rank p ∧
            (T.1 a ha).source = .selectReturn r choice' ∧
            r.word = final.word ∧ r.side = final.side ∧
            r.odd = final.odd ∧ r.frame = final.frame ∧ r.position = q := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p hp hk final choice hsrc q hq
    obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 p hp
    cases href : (raw.parent p).atom.ref with
    | seed seedPosition =>
      have hinit := hseedC seedPosition href
      rw [hsrc] at hinit
      simp only [AuthSource.Initial] at hinit
    | birth m =>
      obtain ⟨parent, hpp, -, edge⟩ := hbirthC m href
      have hparent : history.rank parent < N := lt_trans hpp hp
      change AuthSourceEdge (.birth (history.rank p))
        (T.1 parent hparent).source (T.1 p hp).source at edge
      rw [hsrc] at edge
      generalize hps : (T.1 parent hparent).source = ps at edge
      cases edge with
      | selectReset before after oldChoice edge =>
        rw [return_prior] at hq
        exact (retPrior_nil edge.2.2.2.2.2.2.2.2.2.1
          edge.2.2.2.2.2.2.2.2.2.2 hq).elim
      | selectReturn before after oldChoice edge =>
        obtain ⟨word, side, odd, frame, column, row, key, state, written, step⟩ := edge
        have hstep : q ∈ (AuthSource.selectReturn (code := code) (hcode := hcode)
              (hseed := hseed) before choice).prior ∨ q = before.position := by
          rw [return_prior] at hq ⊢
          exact ret_prior_step before side odd frame
            (congrArg (fun w : Tile.Construction.Passes.Out.OutgoingSource.WordVersion =>
                w.bits.length) word)
            column step hq
        rcases hstep with hprior | hsite
        · obtain ⟨a, ha, r, choice', hlt, hreg, hw, hs, ho, hf, hposition⟩ :=
            ih (history.rank parent) (hk ▸ hpp) parent hparent rfl
              before choice hps q hprior
          exact ⟨a, ha, r, choice', lt_trans hlt hpp, hreg,
            hw.trans word, hs.trans side, ho.trans odd, hf.trans frame, hposition⟩
        · exact ⟨parent, hparent, before, choice, hpp, hps,
            word, side, odd, frame, hsite.symm⟩

/-- The same actual writer, in the precise prior-relative interface used
by SourceCover. Membership is a static source-list obligation, not an
assumed earlier writer, occupancy, material, or registration producer. -/
theorem return_prior_selectorWriter {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (final : SelectReturnRole) (choice : EntryRef)
    (hsrc : ((prevOf T c hc) p hp).source = .selectReturn final choice)
    (q : Position 3)
    (hq : q ∈ (AuthSource.selectReturn (code := code) (hcode := hcode)
      (hseed := hseed) final choice).prior) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c),
      SelectorWriter final ((prevOf T c hc) a ha).source ∧
      ((prevOf T c hc) a ha).source.move.1 = q := by
  obtain ⟨a, haN, r, choice', hap, hreg, hw, hs, ho, hf, hsite⟩ :=
    return_prior_writer T (history.rank p) p (hc ▸ hp) rfl final choice hsrc q hq
  have ha : history.rank a < history.rank c := lt_trans hap hp
  refine ⟨a, ha, ?_, ?_⟩
  · change SelectorWriter final (T.1 a (hc ▸ ha)).source
    rw [hreg]
    exact ⟨hw, hs, ho, hf⟩
  · change (T.1 a (hc ▸ ha)).source.move.1 = q
    rw [hreg]
    exact hsite

end

end Tile.Construction.Select.PhaseZeroReturnCover

namespace Tile.Construction.Select.ReturnGuardGeometry

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.BtermLiftJ

noncomputable section

theorem first_cap_get :
    (lowerPiece .first)[25]? =
      some (((0, 18, 1) : Pt), RT.role (.lower .first 25)) := by
  rfl

theorem middle_exit_get :
    (lowerPiece .middle)[27]? =
      some (((0, 19, 0) : Pt), RT.role (.lower .middle 27)) := by
  rfl

theorem head_stop_get :
    headPiece[33]? = some (((0, 25, 4) : Pt), RT.role (.head 33)) := by
  rfl

theorem lower_mem_seg {ph : Tile.Construction.Family.SelectKeyedRoute.Phase}
    {a : Pt × RT} (ha : a ∈ lowerPiece ph) : a ∈ segPiece ph := by
  simp only [segPiece, List.mem_append]
  tauto

/-- A specified middle segment occurs in the actual descending segment list. -/
theorem middle_move_mem_segs : ∀ (m k : Nat), 1 ≤ k → k ≤ m →
    ∀ a ∈ segPiece .middle, toMove (sh k) a ∈ segsM m
  | 0, k, hk, hkm, a, ha => by omega
  | m + 1, k, hk, hkm, a, ha => by
      by_cases he : k = m + 1
      · subst k
        exact List.mem_append_left _ (List.mem_map_of_mem ha)
      · exact List.mem_append_right _
          (middle_move_mem_segs m k hk (by omega) a ha)

theorem body_cap_move_mem (m : Nat) :
    toMove (sh (m + 1)) (((0, 18, 1) : Pt), RT.role (.lower .first 25)) ∈ bodyM m := by
  have h := lower_mem_seg (List.mem_of_getElem? first_cap_get)
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem h))

theorem body_exit_move_mem (m k : Nat) (hk : 1 ≤ k) (hkm : k ≤ m) :
    toMove (sh k) (((0, 19, 0) : Pt), RT.role (.lower .middle 27)) ∈ bodyM m := by
  have h := middle_move_mem_segs m k hk hkm _
    (lower_mem_seg (List.mem_of_getElem? middle_exit_get))
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))

theorem body_stop_move_mem (m : Nat) :
    toMove (sh 0) (((0, 25, 4) : Pt), RT.role (.head 33)) ∈ bodyM m := by
  have h := List.mem_map_of_mem (f := toMove (sh 0))
    (List.mem_of_getElem? head_stop_get)
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h))

/-- Literal source-origin arithmetic, with the valid-column bound retained. -/
theorem columnOrigin_eq (length column : Nat) (hcol : column < length) :
    columnOrigin length column = pos (32 * (column : Int)) 0 0 := by
  have hsub : (length - 1 - column : Nat) + column = length - 1 :=
    Nat.sub_add_cancel (by omega)
  have hi : ((length - 1 - column : Nat) : Int) + (column : Int) =
      ((length - 1 : Nat) : Int) := by exact_mod_cast hsub
  funext axis
  fin_cases axis <;>
    simp [columnOrigin, stationOrigin, Position.translate,
      Tile.Construction.Passes.Driver.Driver.origin_apply,
          Tile.Construction.Passes.Delay.Driver.driver, pos] <;> omega

/-- The final exit and cap coincide at this actual return-body cell. -/
theorem body_cap_mem (length : Nat) (hlen : 0 < length) :
    Position.translate (columnOrigin length (length - 1)) (pos 31 18 1) ∈
      (bodyM (length - 1)).map Prod.fst := by
  have hm := List.mem_map_of_mem (f := Prod.fst) (body_cap_move_mem (length - 1))
  have hp :
      (toMove (sh (length - 1 + 1))
        (((0, 18, 1) : Pt), RT.role (.lower .first 25))).1 =
        Position.translate (columnOrigin length (length - 1)) (pos 31 18 1) := by
    rw [columnOrigin_eq length (length - 1) (by omega)]
    funext axis
    fin_cases axis <;> simp [toMove, P, sh, Position.translate, pos] <;> ring
  rw [hp] at hm
  exact hm

/-- Every nonfinal exit is written by its actual middle-return lower path. -/
theorem body_nonfinal_exit_mem (length column : Nat) (hcol : column + 1 < length) :
    Position.translate (columnOrigin length column) (pos 31 19 0) ∈
      (bodyM (length - 1)).map Prod.fst := by
  have hm := List.mem_map_of_mem (f := Prod.fst)
    (body_exit_move_mem (length - 1) (column + 1) (by omega) (by omega))
  have hp :
      (toMove (sh (column + 1))
        (((0, 19, 0) : Pt), RT.role (.lower .middle 27))).1 =
        Position.translate (columnOrigin length column) (pos 31 19 0) := by
    rw [columnOrigin_eq length column (by omega)]
    funext axis
    fin_cases axis <;> simp [toMove, P, sh, Position.translate, pos] <;> ring
  rw [hp] at hm
  exact hm

/-- The next-pass stop comes from the old return's head path, before its last cell. -/
theorem body_stop_mem (m : Nat) :
    pos (-1) 25 4 ∈ (bodyM m).map Prod.fst := by
  have hm := List.mem_map_of_mem (f := Prod.fst) (body_stop_move_mem m)
  have hp : (toMove (sh 0) (((0, 25, 4) : Pt), RT.role (.head 33))).1 =
      pos (-1) 25 4 := by
    funext axis
    fin_cases axis <;> simp [toMove, P, sh, pos]
  rw [hp] at hm
  exact hm

/-- Reusing the actual return list changes tile spelling only, not its positions. -/
theorem returnMoves_cells {word : WordVersion} {side : Fin 4} {odd : Bool} {start : Nat}
    (exit : Dispatch.CbpExit word side odd start) :
    exit.returnMoves.map Prod.fst = (bodyM (word.bits.length - 1)).map Prod.fst := by
  simp [Dispatch.CbpExit.returnMoves, List.map_map, Function.comp_def]

/-- Phase zero is the existing root frame shifted by 17 in its local y direction. -/
theorem phaseZero_place (root : Dispatch.Root) (o p : Position 3) :
    (root.phaseFrame 0).place (Position.translate o p) =
      root.frame.place (Position.translate o (Position.translate (pos 0 17 0) p)) := by
  rw [Dispatch.Root.phaseFrame, Tile.Construction.Tower.PredCell.shift_place]
  congr 1
  funext axis
  simp only [Position.translate, Pi.add_apply]
  norm_num
  omega

theorem shift_exit_final :
    Position.translate (pos 0 17 0) (Tile.Construction.Passes.Delay.Driver.exitGuard true) =
      pos 31 18 1 := by
  funext axis
  fin_cases axis <;> norm_num [Position.translate, pos,
      Tile.Construction.Passes.Delay.Driver.exitGuard]

theorem shift_exit_nonfinal :
    Position.translate (pos 0 17 0) (Tile.Construction.Passes.Delay.Driver.exitGuard false) =
      pos 31 19 0 := by
  funext axis
  fin_cases axis <;> norm_num [Position.translate, pos,
      Tile.Construction.Passes.Delay.Driver.exitGuard]

theorem shift_cap :
    Position.translate (pos 0 17 0) (pos 31 1 1) = pos 31 18 1 := by
  funext axis
  fin_cases axis <;> norm_num [Position.translate, pos,
      Tile.Construction.Passes.Delay.Driver.exitGuard]

end

end Tile.Construction.Select.ReturnGuardGeometry

namespace Tile.Construction.Select.PhaseZeroReturnCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem nativeFrame_place_injective (frame : NativeFrame) :
    Function.Injective frame.place :=
  (Position.translate_injective _).comp (QuarterTurn.rotatePosition_injective _)

theorem exit_output_length (final : SelectReturnRole) :
    final.exit.output.length = final.word.bits.length := by
  simp only [Dispatch.CbpExit.output, List.length_append, List.length_singleton]
  rw [final.exit.trace.path.length, List.length_take,
    Nat.min_eq_left (Nat.le_of_lt final.exit.column.isLt)]
  exact final.exit.final

theorem phaseZero_bits (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (zero : phase.val = 0) : (root.phaseWord phase.val).bits = root.word.bits := by
  change root.rawPhaseWord phase.val = root.word.bits
  rw [zero]
  exact root.word_eq.symm

/-- The endpoint already calculated in Tile.Construction.Tower.PredCell.select_dispatch_predCell. -/
theorem return_terminal_position (final : SelectReturnRole)
    (body : final.extra = false)
    (last : final.index.val + 1 = final.moves.length) :
    final.position = final.frame.place (pos (-1) 18 0) :=
  Tile.Construction.Select.PhaseZeroParentCover.selectReturn_last_position final body last

/-- Actual phase-zero cap, stop and all exit writers. The conclusion uses
the literal sites of the unchanged strip and the actual prior source.
Its only inputs are the existing tower, root binding and phase-zero case. -/
theorem phaseZero_return_covers {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (zero : phase.val = 0)
    (binding : SelectedRootBindingPrior (prevOf T c hc) root) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.cbp phase))
      ⟨.cap, (root.phaseFrame phase.val).place
        (Position.translate
          (columnOrigin (root.phaseWord phase.val).bits.length
            ((root.phaseWord phase.val).bits.length - 1)) (pos 31 1 1))⟩) ∧
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.cbp phase))
      ⟨.stop, (root.phaseFrame phase.val).place (pos (-1) 8 4)⟩) ∧
    ∀ column : Fin (root.phaseWord phase.val).bits.length,
      Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.cbp phase))
        ⟨.exit column.val (decide (column.val + 1 = (root.phaseWord phase.val).bits.length)),
          (root.phaseFrame phase.val).place
            (Position.translate (columnOrigin (root.phaseWord phase.val).bits.length column.val)
              (Tile.Construction.Passes.Delay.Driver.exitGuard
                (decide (column.val + 1 = (root.phaseWord phase.val).bits.length))))⟩) := by
  obtain ⟨selected, terminal, role, final, choice, hs, ht,
    selectedRef, selectedSource, terminalSource, take, word, writtenPrefixProof,
    output, body, last, owner, side, parity, frame,
    finalSide, finalParity, finalFrame⟩ := binding
  have finalOwner : final.word.sender = root.word.sender := by
    rw [← word]
    exact owner
  have lengthEq : (root.phaseWord phase.val).bits.length = final.word.bits.length := by
    rw [phaseZero_bits root phase zero, output, exit_output_length]
  have positive : 0 < final.word.bits.length :=
    lt_of_le_of_lt (Nat.zero_le _) final.exit.column.isLt
  have cover : ∀ (need : Need) (q : Position 3),
      q ∈ (Tile.Construction.Passes.Out.BtermLiftJ.bodyM (final.word.bits.length - 1)).map
          Prod.fst →
      q ≠ pos (-1) 18 0 → need.position = final.frame.place q →
      Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.cbp phase)) need) := by
    intro need q member different site
    have hm : final.moves = final.exit.returnMoves := by
      unfold SelectReturnRole.moves
      exact if_neg (by simp [body])
    have cellMem : q ∈ final.moves.map Prod.fst := by
      rw [hm, Tile.Construction.Select.ReturnGuardGeometry.returnMoves_cells]
      exact member
    have listed : final.frame.place q ∈
        final.moves.map (fun m => final.frame.place m.1) := by
      obtain ⟨m, hm, hq⟩ := List.mem_map.mp cellMem
      exact List.mem_map.mpr ⟨m, hm, congrArg final.frame.place hq⟩
    have prior := completed_return_prior_of_mem (code := code) (hcode := hcode) (hseed := hseed)
        final choice last (final.frame.place q)
      listed (by
        intro he
        exact different (nativeFrame_place_injective final.frame
          (he.trans (return_terminal_position final body last))))
    obtain ⟨a, ha, allowed, writerSite⟩ :=
      return_prior_selectorWriter T c hc terminal ht final choice terminalSource
        (final.frame.place q) prior
    let writer := ((prevOf T c hc) a ha).source
    let recipe : Recipe code hcode hseed (.dispatch root (.cbp phase)) need :=
      .selectPhaseZero root phase need zero final choice writer allowed
        output finalOwner finalSide finalParity finalFrame body last
        (writerSite.trans site.symm)
    refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
    · intro s hwriter
      change some writer = some s at hwriter
      cases hwriter
      exact ⟨a, ha, rfl⟩
    · intro s haux
      change s ∈ [AuthSource.selectReturn final choice] at haux
      have heq := List.mem_singleton.mp haux
      subst s
      exact ⟨terminal, ht, terminalSource⟩
  refine ⟨?_, ?_, ?_⟩
  · apply cover _ (Position.translate
      (columnOrigin final.word.bits.length (final.word.bits.length - 1)) (pos 31 18 1))
    · exact Tile.Construction.Select.ReturnGuardGeometry.body_cap_mem _ positive
    · intro he
      rw [Tile.Construction.Select.ReturnGuardGeometry.columnOrigin_eq _ _ (by omega)] at he
      have hz := congrFun he 2
      simp [Position.translate, pos] at hz
    · change (root.phaseFrame phase.val).place
          (Position.translate (columnOrigin (root.phaseWord phase.val).bits.length
            ((root.phaseWord phase.val).bits.length - 1)) (pos 31 1 1)) = _
      rw [lengthEq, (show root.phaseFrame phase.val = root.phaseFrame 0 from congrArg
          root.phaseFrame zero), Tile.Construction.Select.ReturnGuardGeometry.phaseZero_place,
        Tile.Construction.Select.ReturnGuardGeometry.shift_cap, finalFrame]
  · apply cover _ (pos (-1) 25 4)
    · exact Tile.Construction.Select.ReturnGuardGeometry.body_stop_mem _
    · intro he
      have hz := congrFun he 2
      simp [pos] at hz
    · change (root.phaseFrame phase.val).place (pos (-1) 8 4) = _
      rw [(show root.phaseFrame phase.val = root.phaseFrame 0 from congrArg root.phaseFrame zero),
        Dispatch.Root.phaseFrame, Tile.Construction.Tower.PredCell.shift_place, finalFrame]
      congr 1
      funext axis
      fin_cases axis <;> norm_num [Position.translate, pos, Pi.add_apply]
  · intro column
    have hcolumn : column.val < final.word.bits.length := by
      rw [← lengthEq]
      exact column.isLt
    by_cases hfinal : column.val + 1 = final.word.bits.length
    · have hcolumnEq : column.val = final.word.bits.length - 1 := by omega
      apply cover _ (Position.translate
        (columnOrigin final.word.bits.length (final.word.bits.length - 1)) (pos 31 18 1))
      · exact Tile.Construction.Select.ReturnGuardGeometry.body_cap_mem _ positive
      · intro he
        rw [Tile.Construction.Select.ReturnGuardGeometry.columnOrigin_eq _ _ (by omega)] at he
        have hz := congrFun he 2
        simp [Position.translate, pos] at hz
      · change (root.phaseFrame phase.val).place
            (Position.translate (columnOrigin (root.phaseWord phase.val).bits.length column.val)
              (Tile.Construction.Passes.Delay.Driver.exitGuard
                (decide (column.val + 1 = (root.phaseWord phase.val).bits.length)))) = _
        simp only [lengthEq, hfinal, decide_true]
        rw [(show root.phaseFrame phase.val = root.phaseFrame 0 from congrArg root.phaseFrame zero),
            Tile.Construction.Select.ReturnGuardGeometry.phaseZero_place,
          Tile.Construction.Select.ReturnGuardGeometry.shift_exit_final, hcolumnEq, finalFrame]
    · apply cover _ (Position.translate
        (columnOrigin final.word.bits.length column.val) (pos 31 19 0))
      · exact Tile.Construction.Select.ReturnGuardGeometry.body_nonfinal_exit_mem _ _ (by omega)
      · intro he
        rw [Tile.Construction.Select.ReturnGuardGeometry.columnOrigin_eq _ _ hcolumn] at he
        have hy := congrFun he 1
        simp [Position.translate, pos] at hy
      · change (root.phaseFrame phase.val).place
            (Position.translate (columnOrigin (root.phaseWord phase.val).bits.length column.val)
              (Tile.Construction.Passes.Delay.Driver.exitGuard
                (decide (column.val + 1 = (root.phaseWord phase.val).bits.length)))) = _
        simp only [lengthEq, hfinal, decide_false]
        rw [(show root.phaseFrame phase.val = root.phaseFrame 0 from congrArg root.phaseFrame zero),
            Tile.Construction.Select.ReturnGuardGeometry.phaseZero_place,
          Tile.Construction.Select.ReturnGuardGeometry.shift_exit_nonfinal, finalFrame]

/-- The actual return-written cases of the unchanged needs list. The tag
test is only a case split of its existing Kind, not an additional premise. -/
theorem phaseZero_return_mem_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (zero : phase.val = 0)
    (binding : SelectedRootBindingPrior (prevOf T c hc) root)
    (need : Need) (member : need ∈ needs hcode hseed (.dispatch root (.cbp phase)))
    (kind : match need.kind with | .exit _ _ | .cap | .stop => True | _ => False) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.cbp phase)) need) := by
  have covers := phaseZero_return_covers T c hc root phase zero binding
  simp only [needs, strip] at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨column, _, atColumn⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atColumn
    rcases atColumn with rfl | rfl
    · exact kind.elim
    · exact covers.2.2 column
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact covers.1
    · exact covers.2.1
    · exact kind.elim

/-- Indexed interface consumed by EntryRecipeCover, for every exit, cap,
or stop index of the actual phase-zero entry strip. -/
theorem phaseZero_return_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (zero : phase.val = 0)
    (binding : SelectedRootBindingPrior (prevOf T c hc) root)
    (i : Fin (needs hcode hseed (.dispatch root (.cbp phase))).length)
    (kind : match ((needs hcode hseed (.dispatch root (.cbp phase))).get i).kind with
      | .exit _ _ | .cap | .stop => True | _ => False) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.cbp phase))
      ((needs hcode hseed (.dispatch root (.cbp phase))).get i)) := by
  exact phaseZero_return_mem_cover T c hc root phase zero binding _
    (List.mem_iff_get.mpr ⟨i, rfl⟩) kind

end

end Tile.Construction.Select.PhaseZeroReturnCover



end

-- source: Tile.Construction.Select.EntryRecipeCover
section

set_option autoImplicit false

namespace Tile.Construction.Select.EntryRecipeCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length=1}

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The five original strip tags exclude receiver-cut needs. -/
theorem strip_not_cut (word : WordVersion) (frame : NativeFrame) {need : Need}
    (member : need∈strip word frame) : need.kind≠.cut := by
  intro kind
  unfold strip at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨column,_,here⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at here
    rcases here with rfl | rfl <;> cases kind
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl <;> cases kind

end

end Tile.Construction.Select.EntryRecipeCover



end

-- source: Tile.Construction.Select.PhaseZeroEntryRecipeCover
section

set_option autoImplicit false

namespace Tile.Construction.Select.PhaseZeroEntryRecipeCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length=1}

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The checked five phase-zero need kinds cover every literal index of
its unchanged CBP strip, retaining the actual selected-root receipts. -/
theorem phaseZero_entry_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (root : Dispatch.Root) (phase : Fin (root.content.n+1))
    (zero : phase.val=0)
    (binding : SelectedRootBindingPrior (prevOf T c hc) root)
    (i : Fin (needs hcode hseed (.dispatch root (.cbp phase))).length) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.cbp phase))
      ((needs hcode hseed (.dispatch root (.cbp phase))).get i)) := by
  cases kind : ((needs hcode hseed (.dispatch root (.cbp phase))).get i).kind with
  | read column bit =>
    exact Tile.Construction.Select.PhaseZeroReadCover.phaseZero_read_branch T c hc root phase zero
        binding i
      (by rw [kind]; trivial)
  | exit column final =>
    exact Tile.Construction.Select.PhaseZeroReturnCover.phaseZero_return_branch T c hc root phase
        zero binding i
      (by rw [kind]; trivial)
  | cap =>
    exact Tile.Construction.Select.PhaseZeroReturnCover.phaseZero_return_branch T c hc root phase
        zero binding i
      (by rw [kind]; trivial)
  | stop =>
    exact Tile.Construction.Select.PhaseZeroReturnCover.phaseZero_return_branch T c hc root phase
        zero binding i
      (by rw [kind]; trivial)
  | parent =>
    exact Tile.Construction.Select.PhaseZeroParentCover.phaseZero_parent_branch (prevOf T c hc)
      root phase zero binding i kind
  | cut =>
    have member := List.get_mem (needs hcode hseed (.dispatch root (.cbp phase))) i
    have inStrip : (needs hcode hseed (.dispatch root (.cbp phase))).get i ∈
        strip (root.phaseWord phase.val) (root.phaseFrame phase.val) := by
      simpa only [needs] using member
    exact False.elim (Tile.Construction.Select.EntryRecipeCover.strip_not_cut _ _ inStrip kind)

/-- The root retained by a registered dispatch stage is the root of its
actual source piece, including every native return and head piece. -/
theorem dispatch_root_of_stage (after : Dispatch.Occurrence) (root : Dispatch.Root)
    (phase : DispatchPhase root)
    (hstage : stage (code := code) (hcode := hcode) (hseed := hseed)
      (.dispatch after)=some (.dispatch root phase)) : after.source.root=root := by
  rw [stage_dispatch] at hstage
  cases hs : after.source <;> simp_all [dStage,Dispatch.SourcePiece.root]

/-- The phase-zero CBP family in the original EntryRecipeCover binders.
The existing selected-root hypothesis supplies the prior binding at the
actual registered dispatch; no binding is added to the caller contract. -/
theorem phaseZero_family_cover_proof {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (reg : AuthRegistration history c)
    (selected : ∀ d : Dispatch.Occurrence, reg.source=.dispatch d →
      SelectedRootBindingPrior (prevOf T c hc) d.source.root)
    (root : Dispatch.Root) (phase : Fin (root.content.n+1))
    (zero : phase.val=0)
    (hstage : stage reg.source=some (.dispatch root (.cbp phase)))
    (i : Fin (needs hcode hseed (.dispatch root (.cbp phase))).length) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.cbp phase))
      ((needs hcode hseed (.dispatch root (.cbp phase))).get i)) := by
  cases registered : reg.source with
  | dispatch after =>
    have binding := selected after registered
    have hr := dispatch_root_of_stage after root (.cbp phase)
      (by simpa only [registered] using hstage)
    rw [hr] at binding
    exact phaseZero_entry_cover T c hc root phase zero binding i
  | receiver context role => cases role <;> simp [registered,stage] at hstage
  | selectStation after choice => simp [registered,stage] at hstage
  | selectReturn after choice => simp [registered,stage] at hstage
  | outgoing after => simp [registered,stage] at hstage

end

end Tile.Construction.Select.PhaseZeroEntryRecipeCover



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Select in
open Tile.Construction.Select.PhaseZeroEntryRecipeCover in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Tower.BirthChain in
open Tile.Construction.Tower.BirthStep in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial in
open Tile.Construction.Passes.Cbp.MaterialStep in
open Tile.Construction.Passes.Out.OutgoingSource in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1} {finish : (simulator code hcode hseed).State} {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (reg : AuthRegistration history c)
    (selected : ∀ d : Dispatch.Occurrence, reg.source=.dispatch d →
      SelectedRootBindingPrior (prevOf T c hc) d.source.root)
    (root : Dispatch.Root) (phase : Fin (root.content.n+1))
    (zero : phase.val=0)
    (hstage : stage reg.source=some (.dispatch root (.cbp phase)))
    (i : Fin (needs hcode hseed (.dispatch root (.cbp phase))).length),
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.cbp phase))
      ((needs hcode hseed (.dispatch root (.cbp phase))).get i)) :=
  @Tile.Construction.Select.PhaseZeroEntryRecipeCover.phaseZero_family_cover_proof
end
