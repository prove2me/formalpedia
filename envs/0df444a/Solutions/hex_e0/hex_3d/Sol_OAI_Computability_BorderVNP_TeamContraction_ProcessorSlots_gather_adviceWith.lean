-- Prove2me | solution 1 for OAI.Computability.BorderVNP.TeamContraction.ProcessorSlots.gather_adviceWith
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T20:39:22.233738+00:00
-- url     : https://prove2.me/submissions/d53d797a-acfa-492e-9ca8-3b05ecc14529

import Mathlib
import Definitions.hex_3f.hex_f1.Def_BorderCalendar433D01
import Definitions.hex_1e.hex_55.Def_BorderChosen433D01
import Definitions.hex_c2.hex_b1.Def_BorderChosen433D02
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_0a.hex_62.Def_BorderMachine433D02
import Definitions.hex_c6.hex_46.Def_BorderMachine433D04
import Definitions.hex_50.hex_33.Def_BorderPacket433D02
import Definitions.hex_ff.hex_b6.Def_BorderStretchReader433
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.VPVNP.MotifGrid
end OAI.Computability.VPVNP.MotifGrid
namespace OAI.Computability.BorderVNP.CellSparse
end OAI.Computability.BorderVNP.CellSparse
namespace OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
end OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
namespace OAI.Computability.BorderVNP.TeamTapeHandoff
end OAI.Computability.BorderVNP.TeamTapeHandoff
namespace OAI.Computability.BorderVNP.Shortening.StaticRows
end OAI.Computability.BorderVNP.Shortening.StaticRows
namespace OAI.Computability.BorderVNP.TeamTapeInputRoute
end OAI.Computability.BorderVNP.TeamTapeInputRoute
namespace OAI.Computability.BorderVNP.TeamLocalClock
end OAI.Computability.BorderVNP.TeamLocalClock
namespace OAI.Computability.BorderVNP.TeamPrivateFragment
end OAI.Computability.BorderVNP.TeamPrivateFragment
namespace OAI.Computability.BorderVNP.TeamRecords
end OAI.Computability.BorderVNP.TeamRecords
namespace OAI.Computability.VPVNP.LiveProgram
end OAI.Computability.VPVNP.LiveProgram
namespace OAI.Computability.BorderVNP.Packing.Directory
end OAI.Computability.BorderVNP.Packing.Directory
namespace OAI.Computability.BorderVNP.GeometryFrameEncoding
end OAI.Computability.BorderVNP.GeometryFrameEncoding
namespace OAI.Computability.BorderVNP.GridPlacement
end OAI.Computability.BorderVNP.GridPlacement
namespace OAI.Computability.BorderVNP.Crossing.Profile.Cell
end OAI.Computability.BorderVNP.Crossing.Profile.Cell
namespace OAI.Computability.BorderVNP.CellSparse.Packet.Source
end OAI.Computability.BorderVNP.CellSparse.Packet.Source
namespace OAI.Computability.BorderVNP.Crossing.CellBox
end OAI.Computability.BorderVNP.Crossing.CellBox
namespace OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
end OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
-- OAI.Computability.VPVNP.RAMRecordIndex
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

variable {α : Type*}

/-- Look up a slot in the flattened array by its group index and within-group offset. -/
theorem getElem?_flatten_rect {rows : List (List α)} {W : ℕ}
    (hw : ∀ r ∈ rows, r.length = W) {v j : ℕ} (hv : v < rows.length) (hj : j < W) :
    rows.flatten[v * W + j]? = rows[v][j]? := by
  induction rows generalizing v with
  | nil => simp at hv
  | cons r rows ih =>
    have hr : r.length = W := hw r (by simp)
    cases v with
    | zero =>
      simpa only [List.flatten_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero] using
        (List.getElem?_append_left (l₁ := r) (l₂ := rows.flatten) (i := j) (hr ▸ hj))
    | succ v =>
      have hv' : v < rows.length := by simpa using hv
      simp only [List.flatten_cons, List.getElem_cons_succ, Nat.succ_mul]
      rw [List.getElem?_append_right (by omega), hr]
      rw [show v * W + W + j - W = v * W + j by omega]
      exact ih (fun t ht ↦ hw t (List.mem_cons_of_mem _ ht)) hv'

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISANatural
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

private theorem readings_update {ι : Type*} [DecidableEq ι] {w : ℕ}
    (s : ι → Word w) (i : ι) (v : Word w) :
    readings (Function.update s i v) = Function.update (readings s) i v.val := by
  funext j
  by_cases h : j = i <;> simp [readings, h]

private theorem eval_addressOp {w : ℕ} {op : BinaryOp} (x y : Word w)
    (h : addressOpFits w op x.val y.val) :
    (op.eval x y).val = addressOp op x.val y.val ∧ ¬ ((op = .div ∨ op = .mod) ∧ y = 0) := by
  cases op <;> simp_all [addressOpFits, addressOp, BinaryOp.eval]
  · exact Nat.mod_eq_of_lt h
  · exact Fin.sub_val_of_le h
  · exact Nat.mod_eq_of_lt h
  · exact ⟨Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt x.isLt), fun he => by simp [he] at h⟩
  · exact ⟨Nat.mod_eq_of_lt ((Nat.mod_lt _ h).trans y.isLt), fun he => by simp [he] at h⟩

/-- The unsigned, read-only straight-line evaluator executes on the physical bank
and true memory with at most one tick per code slot. Its returned word values
are exactly those of the unbounded interpretation. -/
theorem Code.runReadOnly {w : ℕ} (c : Code) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (safe : c.safeReadOnly w (readings pub) (readings m) (readings s)) :
    ∃ es t, Runs pub macros c s m es t m ∧ traceCost es ≤ c.slots ∧
      readings t = c.evalNat (readings pub) (readings m) (readings s) := by
  induction c generalizing s with
  | nop =>
    exact ⟨_,_,Runs.localStep m rfl rfl,le_rfl,rfl⟩
  | constant d v =>
    refine ⟨_,_,Runs.localStep m rfl rfl,le_rfl,?_⟩
    rw [readings_update]
    simp only [evalNat, Fin.val_ofNat, Nat.mod_eq_of_lt safe]
  | publicWord d i | copy d i =>
    exact ⟨_,_,Runs.localStep m rfl rfl,le_rfl,readings_update ..⟩
  | load d a => exact ⟨_,_,Runs.load pub macros d a s m,le_rfl,readings_update ..⟩
  | binary op d x y =>
    obtain ⟨hv,hn⟩ := eval_addressOp (s x) (s y) safe
    refine ⟨_,Function.update s d (op.eval (s x) (s y)),Runs.localStep m (by rfl) (by simp [Code.atom, hn]),le_rfl,?_⟩
    rw [readings_update, hv]
    rfl
  | seq a b iha ihb =>
    obtain ⟨es,t,r,hc,hr⟩ := iha s safe.1
    obtain ⟨fs,u,r',hc',hu⟩ := ihb t (hr ▸ safe.2)
    refine ⟨_,u,r.seq r',?_,?_⟩
    · exact (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add hc hc')
    · simpa only [Code.evalNat, ← hr] using hu
  | ifLt x y a b iha ihb =>
    by_cases guard : s x < s y
    · have hg : readings s x < readings s y := guard
      obtain ⟨es,t,r,hc,hr⟩ := iha s (by simpa [safeReadOnly, hg] using safe)
      refine ⟨_,t,Runs.ifLt (by simpa [guard] using r),?_,?_⟩
      · change 1 + traceCost es ≤ 1 + a.slots + b.slots
        omega
      · simpa only [Code.evalNat, hg, ite_true] using hr
    · have hg : ¬ readings s x < readings s y := guard
      obtain ⟨es,t,r,hc,hr⟩ := ihb s (by simpa [safeReadOnly, hg] using safe)
      refine ⟨_,t,Runs.ifLt (by simpa [guard] using r),?_,?_⟩
      · change 1 + traceCost es ≤ 1 + a.slots + b.slots
        omega
      · simpa only [Code.evalNat, hg, ite_false] using hr
  | ifEq x y a b iha ihb =>
    by_cases guard : s x = s y
    · have hg : readings s x = readings s y := congrArg Fin.val guard
      obtain ⟨es,t,r,hc,hr⟩ := iha s (by simpa [safeReadOnly, hg] using safe)
      refine ⟨_,t,Runs.ifEq (by simpa [guard] using r),?_,?_⟩
      · change 1 + traceCost es ≤ 1 + a.slots + b.slots
        omega
      · simpa only [Code.evalNat, hg, ite_true] using hr
    · have hg : readings s x ≠ readings s y := fun he => guard (Fin.ext he)
      obtain ⟨es,t,r,hc,hr⟩ := ihb s (by simpa [safeReadOnly, hg] using safe)
      refine ⟨_,t,Runs.ifEq (by simpa [guard] using r),?_,?_⟩
      · change 1 + traceCost es ≤ 1 + a.slots + b.slots
        omega
      · simpa only [Code.evalNat, hg, ite_false] using hr
  | _ => exact safe.elim

/-- Protected register values survive address evaluation, independently of all
the loaded words and the path of the conditionals. -/
theorem Code.evalNat_protected (c : Code) (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    {lo : ℕ} (hc : c.protects lo = true) (i : Reg) (hi : i.val < lo) :
    c.evalNat pub mem s i = s i := by
  induction c generalizing s with
  | seq a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
    exact (ihb _ hb).trans (iha s ha)
  | ifEq x y a b iha ihb | ifLt x y a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
    simp only [Code.evalNat]
    split
    · exact iha _ ha
    · exact ihb _ hb
  | constant d _ | publicWord d _ | copy d _ | binary _ d _ _ | load d _ =>
    have hd : lo ≤ d.val := of_decide_eq_true hc
    exact Function.update_of_ne (fun he => by subst i; omega) ..
  | _ => rfl

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAAddressProof
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

private theorem readFrameNat {d a b : Reg} (ha : a ≠ b) (f : Word 8) (pub : Arg → ℕ)
    (mem : ℕ → ℕ) (s : Reg → ℕ) :
    (readFrame d a b f).evalNat pub mem s =
      Function.update (Function.update (Function.update s b f.val) a (pub 0 + f.val)) d
        (frameField pub mem f.val) := by
  simp [readFrame, Code.block, Code.evalNat, addressOp, frameField, Function.update_comm ha,
    ha]

/-- The evaluator scratch registers 62 and 63 hold the frame address and field offset. -/
theorem readFrameFixed (d : Reg) (f : Word 8) (pub : Arg → ℕ)
    (mem : ℕ → ℕ) (s : Reg → ℕ) :
    (readFrame d 62 63 f).evalNat pub mem s =
      Function.update (Function.update (Function.update s 63 f.val) 62 (pub 0 + f.val)) d
        (frameField pub mem f.val) :=
  readFrameNat (by decide) f pub mem s

variable {w : ℕ}

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATableState
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Every register below the protected boundary survives all conditional paths, including
paths with writes to shared memory. -/
theorem Code.fixedEval_protected (c : Code) (pub : Arg → ℕ) (z : NatState) {lo : ℕ}
    (hc : c.protects lo = true) (j : Reg) (hj : j.val < lo) :
    (c.fixedEval pub z).reg j = z.reg j := by
  induction c generalizing z with
  | seq a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
    exact (ihb _ hb).trans (iha z ha)
  | ifEq x y a b iha ihb | ifLt x y a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
    simp only [Code.fixedEval]
    split
    · exact iha _ ha
    · exact ihb _ hb
  | store => rfl
  | _ => exact Code.evalNat_protected _ pub z.mem z.reg hc j hj

private theorem ofWords_update_mem {w : ℕ} (s : Bank w) (m : Memory w) (a : ℕ) (v : Word w) :
    NatState.ofWords s (Function.update m a v) =
      ⟨readings s, Function.update (readings m) a v.val⟩ := by
  apply congrArg (NatState.mk (readings s))
  funext i
  by_cases h : i = a <;> simp [readings, h]

/-- Every safe straight-line path of the natural evaluator executes at word width
`w` with the exact final register and memory readings. -/
theorem Code.runFixed {w : ℕ} (c : Code) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (safe : c.fixedSafe w (readings pub) (.ofWords s m)) :
    BoundedRun pub macros c s m c.slots (· = c.fixedEval (readings pub) (.ofWords s m)) := by
  induction c generalizing s m with
  | seq a b iha ihb =>
    obtain ⟨es,t,mt,ra,ha,he⟩ := iha s m safe.1
    obtain ⟨fs,u,mu,rb,hb,hf⟩ := ihb t mt (he ▸ safe.2)
    refine ⟨_,u,mu,ra.seq rb,(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add ha hb),?_⟩
    simpa only [Code.fixedEval, ← he] using hf
  | ifLt x y a b iha ihb =>
    by_cases h : s x < s y
    · have h' : (NatState.ofWords s m).reg x < (NatState.ofWords s m).reg y := h
      obtain ⟨es,t,mt,r,hc,he⟩ := iha s m (by simpa [Code.fixedSafe,h'] using safe)
      refine ⟨_,_,_,Runs.ifLt (by simpa [h] using r),?_,by simpa [fixedEval,h'] using he⟩
      change 1+traceCost es ≤ 1+a.slots+b.slots
      omega
    · have h' : ¬ (NatState.ofWords s m).reg x < (NatState.ofWords s m).reg y := h
      obtain ⟨es,t,mt,r,hc,he⟩ := ihb s m (by simpa [Code.fixedSafe,h'] using safe)
      refine ⟨_,_,_,Runs.ifLt (by simpa [h] using r),?_,by simpa [fixedEval,h'] using he⟩
      change 1+traceCost es ≤ 1+a.slots+b.slots
      omega
  | ifEq x y a b iha ihb =>
    by_cases h : s x = s y
    · have h' : (NatState.ofWords s m).reg x = (NatState.ofWords s m).reg y := congrArg Fin.val h
      obtain ⟨es,t,mt,r,hc,he⟩ := iha s m (by simpa [fixedSafe,h'] using safe)
      refine ⟨_,_,_,Runs.ifEq (by simpa [h] using r),?_,by simpa [fixedEval,h'] using he⟩
      change 1+traceCost es ≤ 1+a.slots+b.slots
      omega
    · have h' : (NatState.ofWords s m).reg x ≠ (NatState.ofWords s m).reg y := fun e => h (Fin.ext e)
      obtain ⟨es,t,mt,r,hc,he⟩ := ihb s m (by simpa [fixedSafe,h'] using safe)
      refine ⟨_,_,_,Runs.ifEq (by simpa [h] using r),?_,by simpa [fixedEval,h'] using he⟩
      change 1+traceCost es ≤ 1+a.slots+b.slots
      omega
  | store a v => exact ⟨_,_,_,Runs.store pub macros a v s m,le_rfl,ofWords_update_mem ..⟩
  | nop | constant | publicWord | copy | binary | load =>
    obtain ⟨es,t,r,hc,he⟩ := Code.runReadOnly _ pub macros m s safe
    exact ⟨es,t,m,r,hc,congrArg (fun z => NatState.mk z (readings m)) he⟩
  | _ => exact safe.elim

/-- Sequencing bounded executions adds the two time allowances. -/
theorem BoundedRun.seq {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {a b : Code} {s : Bank w} {m : Memory w} {v t : ℕ} {P Q : NatState → Prop}
    (first : BoundedRun pub macros a s m v P)
    (next : ∀ u mu, P (.ofWords u mu) → BoundedRun pub macros b u mu t Q) :
    BoundedRun pub macros (.seq a b) s m (v+t) Q := by
  obtain ⟨es,u,mu,r,hr,hp⟩ := first
  obtain ⟨fs,z,mz,r',hr',hq⟩ := next u mu hp
  exact ⟨_,z,mz,r.seq r',(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add hr hr'),hq⟩

/-- Weaken a postcondition or enlarge the allowed tick budget. -/
theorem BoundedRun.mono {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s : Bank w} {m : Memory w} {v t : ℕ} {P Q : NatState → Prop}
    (run : BoundedRun pub macros c s m v P) (hb : v ≤ t) (hq : ∀ z, P z → Q z) :
    BoundedRun pub macros c s m t Q := by
  obtain ⟨es,u,mu,r,hc,hp⟩ := run
  exact ⟨es,u,mu,r,hc.trans hb,hq _ hp⟩

/-- A native counted loop consumes one guard tick per iteration and one final guard tick.
The supplied invariant includes the actual counter and bound registers at every stage. -/
theorem run_counted_loop {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (x y : Reg) (body : Code) (N cost : ℕ) (P : ℕ → NatState → Prop)
    (regs : ∀ i z, P i z → z.reg x = i ∧ z.reg y = N)
    (step : ∀ i < N, ∀ s m, P i (.ofWords s m) → BoundedRun pub macros body s m cost (P (i+1)))
    (i : ℕ) (hi : i ≤ N) (s : Bank w) (m : Memory w) (hp : P i (.ofWords s m)) :
    BoundedRun pub macros (.whileLt x y body) s m ((N-i)*(cost+1)+1) (P N) := by
  obtain ⟨hx,hy⟩ := regs i _ hp
  change (s x).val = i at hx
  change (s y).val = N at hy
  by_cases h : i = N
  · rw [h] at hp ⊢
    exact ⟨_,s,m,Runs.whileDone (show ¬ (s x).val < (s y).val by omega),by simp [traceCost,tick,
      VPVNP.RAMBuckets.cost,TeamTranscript.Action.extra],hp⟩
  · have hlt : i < N := by omega
    obtain ⟨es,u,mu,r,hc,hq⟩ := step i hlt s m hp
    obtain ⟨fs,z,mz,r',hc',hp'⟩ := run_counted_loop pub macros x y body N cost P regs step
      (i+1) hlt u mu hq
    refine ⟨_,z,mz,Runs.whileStep (show (s x).val < (s y).val by omega) r r',?_,hp'⟩
    change 1 + traceCost (es ++ fs) ≤ _
    rw [show traceCost (es ++ fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
    have he : N-i = (N-(i+1))+1 := by omega
    rw [he, Nat.add_mul, one_mul]
    omega
termination_by N-i

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACheckLoop
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM Finset

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {c a b : Code}
  {s : Bank w} {m : Memory w} {cost ca cb : ℕ} {ok oa ob : Prop} {P Q : NatState → Prop}

/-- A bounded deterministic return can be used as an unconditional stage. -/
theorem BoundedRun.asTest (run : BoundedRun pub macros c s m cost P) (hd : c.deterministic = true) :
    TestRun pub macros c s m cost True P := by
  refine ⟨fun _ => run, ?_⟩
  obtain ⟨gs,u,mu,actual,_,hp⟩ := run
  intro es t mt other
  obtain ⟨_,rfl,rfl⟩ := other.unique_of_deterministic hd actual
  exact ⟨trivial,hp⟩

/-- Relax the budget, identify the success predicate, and weaken the final state. -/
theorem TestRun.mono {cost' : ℕ} {ok' : Prop} (h : TestRun pub macros c s m cost ok P)
    (fit : cost ≤ cost') (test : ok ↔ ok') (weaken : ∀ z, P z → Q z) :
    TestRun pub macros c s m cost' ok' Q :=
  ⟨fun good => (h.complete (test.mpr good)).mono fit weaken, fun r =>
    ⟨test.mp (h.sound r).1, weaken _ (h.sound r).2⟩⟩

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPinsInput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP BurstRAM

namespace ProcessorFields

variable {L : Layout} (r : ProcessorFields L)

/-- Read a rectangular array of processor rows at its row-major address. -/
theorem getElem?_rows {α : Type*} {N W : ℕ} (f : Fin N → List α)
    (hw : ∀ i, (f i).length = W) (i : Fin N) (j : ℕ) (hj : j < W) :
    (List.ofFn f).flatten[i.val * W + j]? = (f i)[j]? := by
  apply (RAMSort.getElem?_flatten_rect (rows := List.ofFn f) (W := W) ?_
    (by simp : i.val < (List.ofFn f).length) hj).trans
  · simp only [List.getElem_ofFn, Fin.eta]
  · intro a ha
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
    exact hw k

/-- A literal lookup reads the original program-prefix or free literal bit at its offset. -/
theorem header_literal (i : Fin L.processors) (j : Fin L.literal) :
    r.header[i.val*L.stride+j.val]? = (r.literal i)[j.val]? := by
  have hj : j.val < L.stride := by unfold Layout.stride; omega
  rw [header, getElem?_rows r.row r.row_length i j hj]
  unfold row TeamTapeInput.inputData
  have lit : j.val < (r.literal i).length := by rw [r.literal_length]; exact j.isLt
  rw [List.append_assoc, List.getElem?_append_left lit]

/-- A preserved literal probe returns the original bit of that processor's literal. -/
theorem ContainsInput.literal {w : ℕ} {r : ProcessorFields L} {m : Memory w}
    (h : r.ContainsInput m) (i : Fin L.processors) (j : Fin L.literal) :
    m (i.val*L.stride+j.val) = TeamTapeInputEmit.headerWord w (r.literal i) j.val := by
  have hj : j.val < L.stride := by unfold Layout.stride; omega
  have ha : i.val * L.stride + j.val < r.header.length := by
    rw [r.header_length]
    exact (Nat.add_lt_add_left hj _).trans_le ((Nat.succ_mul _ _).symm ▸
      Nat.mul_le_mul_right L.stride i.isLt)
  rw [h _ ha]
  simp only [TeamTapeInputEmit.headerWord, r.header_literal]

end ProcessorFields

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAAdviceProof
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Every addressed output word is exactly the processor's original literal word. -/
theorem AdviceLayout.copied_at (a : AdviceLayout) (f : BroadcastFrame) (original : ℕ → ℕ) {i n : ℕ}
    (hi : i < n) : a.copied f original n (a.dst+i) = original (a.src f i) := by simp [copied,hi]

/-- Any physical address outside the output interval retains its original word. -/
theorem AdviceLayout.copied_outside (a : AdviceLayout) (f : BroadcastFrame) (original : ℕ → ℕ)
    {x n : ℕ} (hx : ¬ (a.dst ≤ x ∧ x-a.dst < n)) : a.copied f original n x = original x := by
  simp [copied,hx]

private theorem copied_next_C138 (a : AdviceLayout) (f : BroadcastFrame) (original : ℕ → ℕ) (i : ℕ) :
    Function.update (a.copied f original i) (a.dst+i) (original (a.src f i)) = a.copied f original (i+1) := by
  funext x
  by_cases hx : x = a.dst+i
  · subst x; simp [AdviceLayout.copied]
  · rw [Function.update_of_ne hx]
    unfold AdviceLayout.copied
    split_ifs <;> first | rfl | omega

/-- A requested literal slot is inside the corresponding processor's input segment. -/
theorem AdviceLayout.src_lt_input {a : AdviceLayout} {f : BroadcastFrame} {w base : ℕ}
    (fit : a.Fits f w base) {i : ℕ} (hi : i < a.count) : a.src f i < f.processors*f.stride := by
  have h₁ : a.offset < f.stride := by unfold BroadcastFrame.stride; have := fit.literal; omega
  have h₂ := Nat.mul_le_mul_right f.stride (hi.trans_le fit.count : i < f.processors)
  rw [Nat.succ_mul] at h₂
  unfold src; omega

private theorem advice_setup {w : ℕ} (f : BroadcastFrame) (a : AdviceLayout) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fields : a.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (room : a.Fits f w (pub 0).val) :
    BoundedRun pub macros literalAdviceSetup s m literalAdviceSetup.slots
      (AdviceState a f (readings m) (readings s) 0) := by
  obtain ⟨_,r,p,lit,link,_,_⟩ := image
  obtain ⟨off,count,dst⟩ := fields
  have hs : f.stride < 2^w := by
    have hh := Nat.le_mul_of_pos_left f.stride fit.procs
    exact hh.trans_lt (fit.input.trans_lt (pub 0).isLt)
  have size : (pub 0).val + 28 < 2^w := by have := fit.frame; have := fit.out; omega
  have nonzero : w ≠ 0 := by rintro rfl; simp at size
  have read (d : Reg) (k : Word 8) (hk : k.val ≤ 28) (t : Reg → ℕ) :
      (readFrame d 62 63 k).safeReadOnly w (readings pub) (readings m) t := by
    simp (config := {decide := true}) [readFrame,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits,readings]
    omega
  have guard : ¬ f.processors < a.count := Nat.not_lt.mpr room.count
  have safe : literalAdviceSetup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [literalAdviceSetup,Code.block,readFrameFixed,requireLt,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,r,p,lit,link,off,count,dst,guard,
      room.literal,read _ _ (by decide : (1:Word 8).val ≤ 28),
      read _ _ (by decide : (2:Word 8).val ≤ 28), read _ _ (by decide : (3:Word 8).val ≤ 28),
      read _ _ (by decide : (4:Word 8).val ≤ 28), read _ _ (by decide : (26:Word 8).val ≤ 28),
      read _ _ (by decide : (27:Word 8).val ≤ 28), read _ _ (by decide : (28:Word 8).val ≤ 28)]
    have := fit.three
    unfold BroadcastFrame.stride at hs
    omega
  obtain ⟨es,t,run,cap,val⟩ := literalAdviceSetup.runReadOnly pub macros m s safe
  refine ⟨es,t,m,run,cap,?_⟩
  constructor
  case keep =>
    intro j hj
    exact (congrFun val j).trans (literalAdviceSetup.evalNat_protected _ _ _
      (by decide : literalAdviceSetup.protects 30 = true) j hj)
  case memory => funext x; simp [AdviceLayout.copied,NatState.ofWords]
  all_goals
    change readings t _ = _
    rw [val]
    simp (config := {decide := true}) [literalAdviceSetup,Code.block,
      Code.evalNat,readFrameFixed,addressOp,requireLt,r,p,lit,link,off,count,dst,guard,
      room.literal,BroadcastFrame.stride,Nat.add_comm,Nat.mul_comm]

private theorem advice_bit {w : ℕ} (f : BroadcastFrame) (a : AdviceLayout) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (original : ℕ → ℕ) (bank : Reg → ℕ)
    (fit : f.Fits w (pub 0).val) (room : a.Fits f w (pub 0).val)
    (boolean : ∀ i < a.count, original (a.src f i) < 2)
    (i : ℕ) (hi : i < a.count) (s : Bank w) (m : Memory w)
    (hs : AdviceState a f original bank i (.ofWords s m)) :
    BoundedRun pub macros literalAdviceBit s m literalAdviceBit.slots (AdviceState a f original bank (i+1)) := by
  let st := NatState.ofWords s m
  have off : st.reg 34 = a.offset := hs.off
  have count : st.reg 35 = a.count := hs.count
  have dest : st.reg 36 = a.dst := hs.dst
  have stride : st.reg 38 = f.stride := hs.stride
  have cur : st.reg 39 = i := hs.cursor
  have one : st.reg 40 = 1 := hs.one
  have two : st.reg 41 = 2 := hs.two
  have addr := AdviceLayout.src_lt_input room hi
  have inside : i*f.stride+a.offset < 2^w := addr.trans_le (fit.input.trans (pub 0).isLt.le)
  have outside : ¬ (a.dst ≤ a.src f i ∧ a.src f i - a.dst < i) :=
    fun h => room.sourceDisjoint _ addr ⟨h.1,h.2.trans hi⟩
  have originalBit : st.mem (i*f.stride+a.offset) = original (a.src f i) :=
    (congrFun hs.memory _).trans (a.copied_outside f original outside)
  have bit := boolean i hi
  have stridePos : 0 < f.stride := by unfold BroadcastFrame.stride; have := room.literal; omega
  have procFits : f.processors < 2^w :=
    (Nat.le_mul_of_pos_right _ stridePos).trans_lt (fit.input.trans_lt (pub 0).isLt)
  have safe : literalAdviceBit.fixedSafe w (readings pub) st := by
    simp (config := {decide := true}) [literalAdviceBit,Code.block,Code.fixedSafe,Code.fixedEval,
      requireLt,Code.evalNat,Code.safeReadOnly,addressOpFits,addressOp,cur,stride,off,dest,one,two,originalBit,bit]
    have := room.dest
    have := room.count
    omega
  apply (literalAdviceBit.runFixed pub macros s m safe).mono le_rfl
  intro z hz
  rw [hz]
  constructor
  case keep =>
    intro j hj
    exact (literalAdviceBit.fixedEval_protected (readings pub) st
      (by decide : literalAdviceBit.protects 30 = true) j hj).trans (hs.keep j hj)
  case memory =>
    change (literalAdviceBit.fixedEval (readings pub) st).mem = _
    simp (config := {decide := true}) [literalAdviceBit,Code.block,Code.fixedEval,Code.evalNat,
      requireLt,addressOp,cur,stride,off,dest,two,originalBit,bit,← copied_next_C138]
    exact congrArg (fun b => Function.update b (a.dst+i) (original (a.src f i))) hs.memory
  all_goals
    change (literalAdviceBit.fixedEval (readings pub) st).reg _ = _
    simp (config := {decide := true}) [literalAdviceBit,Code.block,Code.fixedEval,Code.evalNat,
      requireLt,addressOp,cur,one,off,dest,two,stride,originalBit,bit,count]

/-- A fitted finite word table copies exactly the declared physical literal bits.
The formula for the memory image covers every address, including untouched
input tapes and frame slots. Each copied bit uses a constant number of ticks. -/
theorem readLiteralAdvice_run {w : ℕ} (f : BroadcastFrame) (a : AdviceLayout) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fields : a.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (room : a.Fits f w (pub 0).val)
    (boolean : ∀ i < a.count, readings m (a.src f i) < 2) :
    BoundedRun pub macros readLiteralAdvice s m (literalAdviceSetup.slots+a.count*(literalAdviceBit.slots+1)+1)
      (fun z => z.mem = a.copied f (readings m) a.count ∧ ∀ j : Reg, j.val < 30 → z.reg j = (s j).val) := by
  have start := advice_setup f a pub macros s m image fields fit room
  let I := AdviceState a f (readings m) (readings s)
  have loop t mt (h : I 0 (.ofWords t mt)) := run_counted_loop pub macros 39 35 literalAdviceBit
    a.count literalAdviceBit.slots I (fun _ _ h => ⟨h.cursor,h.count⟩)
    (fun i hi => advice_bit f a pub macros (readings m) (readings s) fit room boolean i hi)
    0 (Nat.zero_le _) t mt h
  apply (start.seq loop).mono
  · simp [Nat.add_assoc]
  · exact fun _ h => ⟨h.memory,h.keep⟩

/-- Arbitrary successful native returns have the identical memory image and
preserve the same low registers. -/
theorem readLiteralAdvice_test {w : ℕ} (f : BroadcastFrame) (a : AdviceLayout) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fields : a.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (room : a.Fits f w (pub 0).val)
    (boolean : ∀ i < a.count, readings m (a.src f i) < 2) :
    TestRun pub macros readLiteralAdvice s m (literalAdviceSetup.slots+a.count*(literalAdviceBit.slots+1)+1)
      True (fun z => z.mem = a.copied f (readings m) a.count ∧ ∀ j : Reg, j.val < 30 → z.reg j = (s j).val) :=
  (readLiteralAdvice_run f a pub macros s m image fields fit room boolean).asTest (by decide)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAAdviceInput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

variable {w : ℕ} {f : BroadcastFrame} {a : AdviceLayout} {L : Pins.Layout}
  {pub : Arg → Word w} {m : Memory w}

private theorem same_geometry (broadcast : f.At (readings pub) (readings m))
    (pins : Pins.Frame L (readings pub) (readings m)) :
    f.processors = L.processors ∧ f.literal = L.literal ∧ f.stride = L.stride := by
  obtain ⟨_,teams,proc,lit,link,_,_⟩ := broadcast
  refine ⟨proc.symm.trans pins.processors,lit.symm.trans pins.literal,?_⟩
  rw [BroadcastFrame.stride,Pins.Layout.stride,Pins.Layout.offset,teams.symm.trans pins.teams,
    lit.symm.trans pins.literal,link.symm.trans pins.link]
  omega

/-- A physical advice word is the actual specified bit of the specified
processor's original literal field, including program-prefix bits. -/
theorem AdviceLayout.src_literal {r : Pins.ProcessorFields L}
    (broadcast : f.At (readings pub) (readings m)) (pins : Pins.Frame L (readings pub) (readings m))
    (input : r.ContainsInput m) (i : Fin L.processors)
    (j : Fin L.literal) (off : j.val = a.offset) :
    m (a.src f i) = TeamTapeInputEmit.headerWord w (r.literal i) j := by
  have h := (same_geometry broadcast pins).2.2
  simpa only [src,h,← off] using input.literal i j

private theorem headerWord_lt_two (bits : List Bool) (i : ℕ) :
    (TeamTapeInputEmit.headerWord w bits i).val < 2 := by
  have hb : (bits[i]?.getD false).toNat ≤ 1 := by cases (bits[i]?.getD false) <;> decide
  change (bits[i]?.getD false).toNat % 2^w < 2
  exact (Nat.mod_le ..).trans_lt (by omega)

/-- Every source word of the fitted copy is Boolean by the initialized tape
layout; no separate advice-bit premise is needed. -/
theorem AdviceLayout.source_bits {r : Pins.ProcessorFields L}
    (broadcast : f.At (readings pub) (readings m)) (pins : Pins.Frame L (readings pub) (readings m))
    (input : r.ContainsInput m) (room : a.Fits f w (pub 0).val) :
    ∀ i < a.count, readings m (a.src f i) < 2 := by
  intro i hi
  obtain ⟨procs,lit,_⟩ := same_geometry broadcast pins
  let k : Fin L.processors := ⟨i,procs ▸ hi.trans_le room.count⟩
  let j : Fin L.literal := ⟨a.offset,lit ▸ room.literal⟩
  change (m (a.src f k)).val < 2
  rw [AdviceLayout.src_literal broadcast pins input k j rfl]
  exact headerWord_lt_two (r.literal k) j

/-- The accepted startup execution copies bits from the actual parser fields
to consecutive destination addresses and preserves every other physical word. -/
theorem readLiteralAdvice_processorFields (macros : TeamOpcode.Macros w 8) (s : Bank w)
    (r : Pins.ProcessorFields L) (broadcast : f.At (readings pub) (readings m))
    (pins : Pins.Frame L (readings pub) (readings m)) (input : r.ContainsInput m)
    (fields : a.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (room : a.Fits f w (pub 0).val) :
    TestRun pub macros readLiteralAdvice s m (literalAdviceSetup.slots+a.count*(literalAdviceBit.slots+1)+1)
      True (fun z => z.mem = a.copied f (readings m) a.count ∧
        (∀ j : Reg, j.val < 30 → z.reg j = (s j).val) ∧
        ∀ i : Fin L.processors, i.val < a.count → ∀ j : Fin L.literal, j.val = a.offset →
          z.mem (a.dst+i) = (TeamTapeInputEmit.headerWord w (r.literal i) j).val) := by
  apply (readLiteralAdvice_test f a pub macros s m broadcast fields fit room
    (AdviceLayout.source_bits broadcast pins input room)).mono le_rfl Iff.rfl
  rintro z ⟨hm,hr⟩
  refine ⟨hm,hr,?_⟩
  intro i hi j off
  rw [hm,a.copied_at f (readings m) hi]
  exact congrArg Fin.val (AdviceLayout.src_literal broadcast pins input i j off)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionInputParser
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP UniversalMachine Diagonal.Layout RoutingISA.Pins

variable {R r t d link inner n a : ℕ} {Edge : Type}

/-- Enumerating the pinned literal tail restores the exact length fields and free bits. -/
theorem ofFn_cutTail (n size inner : ℕ) (free : Fin a → Bool) :
    List.ofFn (cutTail n size inner free) =
      TeamTapeInput.parameters (TeamTapeInput.digits n size) (TeamTapeInput.digits n inner)
        ++ List.ofFn free := by
  apply List.ext_getElem
  · rw [List.length_ofFn, List.length_append, TeamTapeInput.length_parameters, List.length_ofFn]; rfl
  · intros; simp [cutTail]

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionInputEntry
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP UniversalMachine BurstRAM RAMSerialization RAMTape TeamTapeInput

/-- Enumerating a site's startup tail gives the precise public parameters and advice bytes. -/
theorem ofFn_entryTail {a : ℕ} (w n start H : ℕ) (free : Fin a → Bool) :
    List.ofFn (entryTail w n start H free) = Entry.setupBits w n start H ++ List.ofFn free := by
  apply List.ext_getElem
  · rw [List.length_ofFn,List.length_append,length_setupBits,List.length_ofFn]
  · intros; simp [entryTail]

variable {R r a inner : ℕ} {Edge : Type}

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionSiteLiteral
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM TeamTapeHandoff
open Wires

variable {k reg w r : ℕ}

/-- The fixed literal position contains the chosen advice bit even when the site
omits one or both of the optional metadata fields. -/
theorem payload_advice {a : ℕ} (pub : Fin k → Word w) (H limit burst : Word w) (start : Frame w reg)
    (j : Fin r) (e n : ℕ) (advice : Bool) (free : Fin a → Bool) :
    (payload pub H limit burst start j e n advice free)[prefixCapacity r k reg w n]? = some advice := by
  let pref := sitePrefix pub H limit burst start j e n
  let cap := prefixCapacity r k reg w n
  have hl : (pref ++ List.replicate (cap-pref.length) false).length = cap := by
    have h := sitePrefix_length_le pub H limit burst start j e n
    simp [cap,pref]; omega
  change (((pref ++ List.replicate (cap-pref.length) false) ++ [advice]) ++ List.ofFn free)[cap]? = _
  rw [List.append_assoc, List.getElem?_append_right hl.le, hl, Nat.sub_self]
  rfl

/-- Reading the pinned site-specific fields as one finite bit array recovers their original order. -/
theorem ofFn_payloadBits {a : ℕ} (pub : Fin k → Word w) (H limit burst : Word w) (start : Frame w reg)
    (j : Fin r) (e n : ℕ) (advice : Bool) (free : Fin a → Bool) :
    List.ofFn (payloadBits pub H limit burst start j e n advice free) =
      payload pub H limit burst start j e n advice free := by
  apply List.ext_getElem
  · rw [List.length_ofFn, payload_length]
  · intros; simp [payloadBits]

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionSiteAdvice
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine TeamTapeHandoff RoutingISA RoutingISA.Pins

variable {p reg k routines m g R r w a : ℕ} {Q Γ : Type} [Fintype Q]
variable (physical : VPVNP.UniversalMachine.Program)
variable (P : TeamOpcode.Program p reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

/-- The actual word loaded from the common literal offset encodes this processor's chosen
advice bit, including at the first owner and at sites with a second virtual block. -/
theorem literal_adviceWith (d link n e : ℕ) (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1)) (j : Fin r)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) :
    let G := wiringWith physical P S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    TeamTapeInputEmit.headerWord w (F.literal j) (adviceOffsetWith physical r k reg w n) =
      TeamTapeInputEmit.word w (S.advice u j).toNat := by
  intro G F
  let pr := physical
  let stride := entryStride pr (w+1) n (prefixCapacity r k reg w n+1+a) R link
  let interior := Wires.innerWidth r reg w e (w+1)
  let first := programPrefix pr ++ TeamTapeInput.parameters (TeamTapeInput.digits n stride)
    (TeamTapeInput.digits n interior) ++ TeamTapeInput.Entry.setupBits (w+1) n (j.val*stride) (2^e)
  let last := payload (S.publicWords u) S.block S.limit S.burst
    (S.start P u) j e n (S.advice u j) (S.free u j)
  have split : F.literal j = first ++ last := by
    change programPrefix pr ++ List.ofFn (cutTail n stride interior
      (entryTail (w+1) n (j.val*stride) (2^e) (S.siteBits P n e u j))) = _
    rw [ofFn_cutTail,ofFn_entryTail,SiteData.siteBits,ofFn_payloadBits]
    simp only [first,last,List.append_assoc]
  have length : adviceOffsetWith physical r k reg w n = first.length + prefixCapacity r k reg w n := by
    simp [first,adviceOffsetWith,pr,cutWidth,length_setupBits,TeamTapeInput.length_parameters,Nat.add_assoc]
  have bit : last[prefixCapacity r k reg w n]? = some (S.advice u j) := payload_advice ..
  simp only [TeamTapeInputEmit.headerWord, split, length, List.getElem?_append_right (by omega :
    first.length ≤ first.length+prefixCapacity r k reg w n), Nat.add_sub_cancel_left,bit,Option.getD_some]

/-- After the real native gather, all addressed words of the copied packet have the
actual assigned literal bits; outside the packet the original memory is retained. -/
theorem gather_adviceWith (d link n e : ℕ) (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (mem : Memory w)
    (f : BroadcastFrame) (A : AdviceLayout) :
    let G := wiringWith physical P S d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    f.At (readings pub) (readings mem) → Frame L (readings pub) (readings mem) → F.ContainsInput mem →
    A.At (readings pub) (readings mem) → f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    A.offset = adviceOffsetWith physical r k reg w n →
    TestRun pub mac readLiteralAdvice s mem (literalAdviceSetup.slots+A.count*(literalAdviceBit.slots+1)+1)
      True (fun z => z.mem = A.copied f (readings mem) A.count ∧
        ∀ i : Fin r, i.val < A.count → z.mem (A.dst+i.val) = (TeamTapeInputEmit.word w (S.advice u i).toNat).val) := by
  intro G L F broadcast pins input «fields» frameRoom room off
  have lit : f.literal = L.literal := broadcast.2.2.2.1.symm.trans pins.literal
  have literal : A.offset < L.literal := lit ▸ room.literal
  have result := readLiteralAdvice_processorFields mac s F broadcast pins input «fields» frameRoom room
  apply result.mono le_rfl Iff.rfl
  rintro z ⟨image,_,copied⟩
  refine ⟨image, fun i hi => ?_⟩
  let j : Fin L.literal := ⟨A.offset,literal⟩
  have loaded := copied i hi j rfl
  have bit := literal_adviceWith physical P S d link n e fit u i pin ext ibase hbase starbase
  change z.mem (A.dst+i.val) = (TeamTapeInputEmit.headerWord w (F.literal i) A.offset).val at loaded
  rw [off] at loaded
  exact loaded.trans (congrArg Fin.val bit)

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end
theorem solution : type_of% @OAI.Computability.BorderVNP.TeamContraction.ProcessorSlots.gather_adviceWith := @OAI.Computability.BorderVNP.TeamContraction.ProcessorSlots.gather_adviceWith
