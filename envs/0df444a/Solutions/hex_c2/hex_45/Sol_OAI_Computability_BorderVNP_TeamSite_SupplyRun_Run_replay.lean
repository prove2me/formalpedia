-- Prove2me | solution 1 for OAI.Computability.BorderVNP.TeamSite.SupplyRun.Run.replay
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T17:01:42.300617+00:00
-- url     : https://prove2.me/submissions/eda2dc09-a2aa-4bef-9470-d0d68e0bdd2e

import Mathlib
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_0a.hex_62.Def_BorderMachine433D02
import Definitions.hex_c6.hex_46.Def_BorderMachine433D04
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
-- OAI.Computability.VPVNP.RAMPrivateLog
section

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

variable {w : ℕ} {C D : Type*}

namespace PrivateRAM

variable {p r k : ℕ}

theorem WriteLog.memory_cons (log : WriteLog w) (key v : Word w) :
    WriteLog.memory ((key, v) :: log) = Function.update (WriteLog.memory log) key v := by
  funext a
  by_cases h : a = key <;> simp [WriteLog.memory, WriteLog.scan, h, Function.update_of_ne]

end PrivateRAM
end BurstRAM

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMSerialization
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSerialization

open BurstRAM RAMMemory

variable {w k : ℕ}

theorem arrayBits_at (a : Fin k → Word w) (i : Fin k) (j : Fin w) :
    arrayBits k w a (finProdFinEquiv (i, j)) = wordBits w (a i) j := by
  simp [arrayBits, Equiv.curry]

theorem wordBits_zero (j : Fin w) : wordBits w 0 j = false := by
  change (finFunctionFinEquiv.symm (0 : Word w) j == 1) = false
  have hz : finFunctionFinEquiv.symm (0 : Word w) j = 0 := by
    apply Fin.ext
    simp [finFunctionFinEquiv_symm_apply_val]
  simp [hz]

variable {α : Type*}

variable {cap : ℕ}

end RAMSerialization

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeUnaryWordValue
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.UnaryWord

open BurstRAM TapeWord

theorem incScan_length (carry : Bool) (bits : List Bool) :
    (incScan carry bits).1.length = bits.length := by
  induction bits generalizing carry with
  | nil => rfl
  | cons b bits ih => simp [incScan, ih]

theorem incScan_value (carry : Bool) (bits : List Bool) :
    value (incScan carry bits).1 + 2 ^ bits.length * (incScan carry bits).2.toNat =
      value bits + carry.toNat := by
  induction bits generalizing carry with
  | nil => simp [incScan, value]
  | cons b bits ih =>
    have h := ih (b && carry)
    have hdigit : (b ^^ carry).toNat + 2 * (b && carry).toNat = b.toNat + carry.toNat := by
      cases b <;> cases carry <;> decide
    simp only [incScan, value, List.length_cons, pow_succ, Nat.mul_right_comm _ 2 _]
    omega

end RAMTape.UnaryWord

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamProbeWordCast
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamProbeEmit

open VPVNP BurstRAM TeamRecords

variable {w : ℕ}

/-- The enlarged word has exactly the old bits followed by a zero. -/
theorem wordBits_widen (a : Word w) : wordBits (widen a) = wordBits a ++ [false] := by
  apply TapeWord.eq_of_length_value
  · simp
  · simp [TapeWord.value_append, TapeWord.value_wordBits, TapeWord.value, widen]

end TeamProbeEmit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeStackLift
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

variable {K L Q R : Type*}

theorem installStacks_eq {ports : K → L} (hp : Function.Injective ports) (base : Stacks L)
    (small : Stacks K) (he : ∀ k, base (ports k) = small k) :
    installStacks ports base small = base := by
  funext l
  by_cases hm : ∃ k, ports k = l
  · obtain ⟨k, rfl⟩ := hm
    rw [installStacks_at hp, he]
  · exact installStacks_outside _ _ (not_exists.mp hm)

variable [DecidableEq K] [DecidableEq L]

end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeAddressLogControl
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.AddressLog

open BurstRAM BurstRAM.PrivateRAM

variable {w : ℕ}

/-- Elementary instruction proofs can be stated directly in terms of a bank. -/
theorem stepPush {Q : Type*} {code : StackCode Port Q} (s : Bank) {u v p b}
    (h : code u = .push p b v) :
    StackStep code u s.stacks v (s.set p (b :: s.stacks p)).stacks := by
  simpa only [Bank.update_stacks] using StackStep.push (s := s.stacks) h

theorem stepPop {Q : Type*} {code : StackCode Port Q} (s : Bank) {u p f}
    (h : code u = .pop p f) :
    StackStep code u s.stacks (f (s.stacks p).head?) (s.set p (s.stacks p).tail).stacks := by
  simpa only [Bank.update_stacks] using StackStep.pop (s := s.stacks) h

end RAMTape.AddressLog

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeISAPorts
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

attribute [instance] FiniteRoutine.finiteState

namespace FiniteRoutine

variable {K L Q : Type}

theorem runs_ofStackCode [Fintype Q] [DecidableEq K] [DecidableEq L]
    {src : StackCode K Q} {ports : K → L} (hp : Function.Injective ports) {entry exit : Q}
    {normal : Q → Bool} (he : normal entry = false) (hx : normal exit = true)
    (hs : ∀ q, normal q = true → (src q).returns = true) (base : Stacks L)
    {t : ℕ} {s u : Stacks K} (h : StackRuns src t entry s exit u) :
    (ofStackCode src ports entry normal).Runs t (installStacks ports base s) (installStacks ports base u) := by
  let labels (q : Q) : Option Q := if normal q then none else some q
  let target := (ofStackCode src ports entry normal).body.standalone
  have hc (q : Q) (hn : (src q).returns = false) : target (labels q) = (src q).rename ports labels := by
    have hq : normal q = false := by
      cases h : normal q with
      | false => rfl
      | true => exact Bool.noConfusion ((hs q h).symm.trans hn)
    simp [target, labels, ofStackCode, ofRoutine, Routine.standalone, Routine.close, hq]
  have lifted := h.lift ports hp labels base hc
  simp only [labels, he, hx, Bool.false_eq_true, ite_false, ite_true] at lifted
  exact lifted

end FiniteRoutine

namespace ISA

open BurstRAM PrivateRAM

variable {r k w p : ℕ}

theorem bank_updateReg (pub : Fin k → Word w) (persistent : Word w) (reg : Fin r → Word w)
    (log : WriteLog w) (i : Fin r) (v : Word w) :
    Function.update (bank pub persistent reg log) (.reg i) (wordBits v) =
      bank pub persistent (Function.update reg i v) log := by
  funext j
  cases j with
  | reg j => by_cases he : j = i <;> simp [bank, he]
  | pub | persistent | work | logPort => simp [bank]

end ISA
end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeRoutinePorts
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

variable {K L Q : Type}

theorem FiniteRoutine.runs_onPorts [DecidableEq K] [DecidableEq L] (r : FiniteRoutine K)
    {ports : K → L} (hp : Function.Injective ports) (base : Stacks L) {t : ℕ} {s out : Stacks K}
    (h : r.Runs t s out) :
    (r.onPorts ports).Runs t (installStacks ports base s) (installStacks ports base out) := by
  have hh (q : Option r.State) (_ : (r.body.standalone q).returns = false) :
      (r.onPorts ports).body.standalone (id q) = (r.body.standalone q).rename ports id := by
    cases q <;> rfl
  exact h.lift ports hp id base hh

theorem installStacks_frame {ports : K → L} (hp : Function.Injective ports)
    {base target : Stacks L} {small : Stacks K} (hin : ∀ k, target (ports k) = small k)
    (hout : ∀ l, (∀ k, ports k ≠ l) → target l = base l) : installStacks ports base small = target := by
  funext l
  by_cases h : ∃ k, ports k = l
  · obtain ⟨k, rfl⟩ := h
    exact (installStacks_at hp base small k).trans (hin k).symm
  · exact (installStacks_outside base small (not_exists.mp h)).trans (hout l (not_exists.mp h)).symm

theorem FiniteRoutine.runs_onPorts_framed [DecidableEq K] [DecidableEq L] (r : FiniteRoutine K)
    {ports : K → L} (hp : Function.Injective ports) {s u : Stacks L} {small out : Stacks K}
    {t : ℕ} (h : r.Runs t small out) (hin : ∀ k, s (ports k) = small k)
    (hu : ∀ k, u (ports k) = out k) (hout : ∀ l, (∀ k, ports k ≠ l) → u l = s l) :
    (r.onPorts ports).Runs t s u := by
  have hrun := r.runs_onPorts hp s h
  rwa [installStacks_frame hp hin (fun _ _ => rfl), installStacks_frame hp hu hout] at hrun

theorem FiniteRoutine.runs_ofStackCode_framed [Fintype Q] [DecidableEq K] [DecidableEq L]
    {src : StackCode K Q} {ports : K → L} (hp : Function.Injective ports) {entry exit : Q}
    {normal : Q → Bool} (he : normal entry = false) (hx : normal exit = true)
    (hs : ∀ q, normal q = true → (src q).returns = true) {s u : Stacks L} {small out : Stacks K}
    {t : ℕ} (h : StackRuns src t entry small exit out) (hin : ∀ k, s (ports k) = small k)
    (hu : ∀ k, u (ports k) = out k) (hout : ∀ l, (∀ k, ports k ≠ l) → u l = s l) :
    (ofStackCode src ports entry normal).Runs t s u := by
  have hrun := runs_ofStackCode hp he hx hs s h
  rwa [installStacks_frame hp hin (fun _ _ => rfl), installStacks_frame hp hu hout] at hrun

end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SliceArithmeticCallClear
section

namespace OAI
namespace Computability
namespace VPVNP

namespace SliceArithmetic.CallClear

open RAMTape

variable {K : Type} [DecidableEq K]

theorem clear_runs (k : K) (s : Stacks K) :
    (clear k).Runs ((s k).length + 1) s (Function.update s k []) := by
  generalize h : s k = bits
  induction bits generalizing s with
  | nil =>
    have step := StackStep.pop (s := s) (code := (clear k).body.standalone)
      (q := some ()) (show (clear k).body.standalone (some ()) = .pop k (fun b => b.map fun _ => ()) from rfl)
    rw [h] at step
    exact .cons step (.nil ..)
  | cons b bs ih =>
    have step := StackStep.pop (s := s) (code := (clear k).body.standalone)
      (q := some ()) (show (clear k).body.standalone (some ()) = .pop k (fun x => x.map fun _ => ()) from rfl)
    rw [h] at step
    have run := ih (Function.update s k bs) (Function.update_self ..)
    rw [Function.update_idem] at run
    exact .cons step run

theorem cleanup_runs (ks : List K) (s : Stacks K) (bound : ℕ)
    (h : ∀ i ∈ ks, (s i).length ≤ bound) :
    ∃ t ≤ ks.length * (bound + 1) + 1, (cleanup ks).Runs t s (erased ks s) := by
  induction ks generalizing s with
  | nil =>
    have he : erased [] s = s := by funext k; simp [erased]
    exact ⟨1, by simp, he.symm ▸ Routine.runs_ret s⟩
  | cons k ks ih =>
    obtain ⟨n, hn, tail⟩ := ih (Function.update s k []) (by
      intro j hj
      by_cases he : j = k
      · simp [he]
      · simpa [Function.update_of_ne he] using h j (List.mem_cons_of_mem k hj))
    have he : erased ks (Function.update s k []) = erased (k :: ks) s := by
      funext j
      by_cases h₁ : j = k <;> by_cases h₂ : j ∈ ks <;> simp [erased, h₁, h₂]
    rw [he] at tail
    have hk := h k (List.mem_cons_self ..)
    refine ⟨_, ?_, (clear_runs k s).followedBy tail⟩
    rw [List.length_cons, Nat.succ_mul]
    omega

end SliceArithmetic.CallClear

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapePrivateISABank
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM

variable {w r k : ℕ}

theorem stagedBank_update_query (pub : Fin k → Word w) (s : Word w) (reg : Fin r → Word w)
    (log : WriteLog w) (query out x : List Bool) :
    Function.update (stagedBank pub s reg log query out) (.logPort .query) x =
      stagedBank pub s reg log x out := by
  funext j
  cases j with
  | logPort j => cases j <;> rfl
  | _ => rfl

theorem stagedBank_update_out (pub : Fin k → Word w) (s : Word w) (reg : Fin r → Word w)
    (log : WriteLog w) (query out x : List Bool) :
    Function.update (stagedBank pub s reg log query out) (.logPort .out) x =
      stagedBank pub s reg log query x := by
  funext j
  cases j with
  | logPort j => cases j <;> rfl
  | _ => rfl

theorem stagedBank_update_reg (pub : Fin k → Word w) (s : Word w) (reg : Fin r → Word w)
    (log : WriteLog w) (query out : List Bool) (i : Fin r) (v : Word w) :
    Function.update (stagedBank pub s reg log query out) (.reg i) (wordBits v) =
      stagedBank pub s (Function.update reg i v) log query out := by
  funext j
  cases j with
  | reg j => by_cases h : j = i <;> simp [stagedBank, bank, h]
  | logPort j => cases j <;> rfl
  | _ => rfl

theorem logPort_injective : Function.Injective (@Port.logPort r k) := fun _ _ => Port.logPort.inj

/-- Installing the ten streams of a native log routine replaces precisely
the staged query, output, and log. The ambient registers are preserved. -/
theorem install_logBank (pub : Fin k → Word w) (s : Word w) (reg : Fin r → Word w)
    (baseLog : WriteLog w) (a : Word w) (out : List Bool) (log : WriteLog w) :
    installStacks Port.logPort (bank pub s reg baseLog) (AddressLog.bank a out log).stacks =
      stagedBank pub s reg log (wordBits a) out := by
  funext j
  cases j with
  | logPort j =>
    rw [installStacks_at logPort_injective]
    cases j <;> rfl
  | reg | pub | persistent | work =>
    rw [installStacks_outside _ _ (by simp)]
    rfl

end RAMTape.ISA

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeAddressLogPhases
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.AddressLog

/-- Compare exactly one complete key, saving both bit streams. -/
theorem keyRuns (eq : Bool) (qbits kbits tail : List Bool) (s : Bank)
    (hlen : qbits.length = kbits.length) :
    StackRuns loadCode (4 * qbits.length + 1) (.key eq)
      ({s with q := qbits, ks := kbits ++ tail} : Bank).stacks (.value (eq && (qbits == kbits)))
      ({s with q := [], ks := tail, sq := qbits.reverse ++ s.sq, sk := kbits.reverse ++ s.sk} : Bank).stacks := by
  induction qbits generalizing eq kbits s with
  | nil =>
    have hk : kbits = [] := List.length_eq_zero_iff.mp hlen.symm
    subst kbits
    simp only [List.nil_append, List.reverse_nil, List.length_nil, Nat.mul_zero, Nat.zero_add,
      beq_self_eq_true, Bool.and_true]
    exact .cons (stepPop _ (show loadCode (.key eq) = _ from rfl)) (.nil ..)
  | cons b bs ih =>
    cases kbits with
    | nil => simp at hlen
    | cons d ds =>
      let st : Bank := {s with sq := b :: s.sq, sk := d :: s.sk}
      have rest := ih (eq && (b == d)) ds st (Nat.succ.inj hlen)
      have first :
          StackRuns loadCode (4 * bs.length + 1 + 1 + 1 + 1 + 1) (.key eq)
            ({s with q := b :: bs, ks := d :: (ds ++ tail)} : Bank).stacks
            (.value ((eq && (b == d)) && (bs == ds)))
            ({st with q := [], ks := tail, sq := bs.reverse ++ st.sq, sk := ds.reverse ++ st.sk} : Bank).stacks :=
        .cons (stepPop _ (show loadCode (.key eq) = _ from rfl))
          (.cons (stepPush _ (show loadCode (.saveQ eq b) = _ from rfl))
            (.cons (stepPop _ (show loadCode (.getK eq b) = _ from rfl))
              (.cons (stepPush _ (show loadCode (.saveK (eq && (b == d)) d) = _ from rfl)) rest)))
      simpa [st, List.reverse_cons, List.append_assoc, Nat.mul_succ, Nat.add_assoc,
        Bool.and_assoc, List.beq_cons_cons] using first

private theorem pair_src (ph : Rewind) (s : Bank) (x y : List Bool) :
    (ph.pair s x y).stacks ph.src = x := by cases ph <;> rfl

private theorem pair_dst (ph : Rewind) (s : Bank) (x y : List Bool) :
    (ph.pair s x y).stacks ph.dst = y := by cases ph <;> rfl

private theorem set_src (ph : Rewind) (s : Bank) (x y z : List Bool) :
    (ph.pair s x y).set ph.src z = ph.pair s z y := by cases ph <;> rfl

private theorem set_dst (ph : Rewind) (s : Bank) (x y z : List Bool) :
    (ph.pair s x y).set ph.dst z = ph.pair s x z := by cases ph <;> rfl

private theorem rewindPair (ph : Rewind) (s : Bank) (x y : List Bool) :
    StackRuns loadCode (2 * x.length + 1) (.rewind ph) (ph.pair s x y).stacks
      ph.next (ph.pair s [] (x.reverse ++ y)).stacks := by
  induction x generalizing y with
  | nil =>
    have h := stepPop (ph.pair s [] y) (show loadCode (.rewind ph) = _ from rfl)
    rw [pair_src, set_src] at h
    exact .cons h (.nil ..)
  | cons b bs ih =>
    have h := stepPop (ph.pair s (b :: bs) y) (show loadCode (.rewind ph) = _ from rfl)
    rw [pair_src, set_src] at h
    have hp := stepPush (ph.pair s bs y) (show loadCode (.put ph b) = _ from rfl)
    rw [pair_dst, set_dst] at hp
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append, Nat.mul_succ, Nat.add_assoc] using StackRuns.cons h (.cons hp (ih (b :: y)))

/-- Consume a saved stream and prepend its reverse to the corresponding live stream. -/
theorem rewindRuns (ph : Rewind) (s : Bank) :
    StackRuns loadCode (2 * (s.stacks ph.src).length + 1) (.rewind ph) s.stacks
      ph.next ((s.set ph.src []).set ph.dst ((s.stacks ph.src).reverse ++ s.stacks ph.dst)).stacks := by
  have h := rewindPair ph s (s.stacks ph.src) (s.stacks ph.dst)
  have he : ph.pair s (s.stacks ph.src) (s.stacks ph.dst) = s := by cases ph <;> rfl
  rwa [he] at h

/-- Produce one zero bit per address bit on an unsuccessful search. -/
theorem zeroRuns (bits : List Bool) (s : Bank) :
    StackRuns loadCode (3 * bits.length + 1) .zero ({s with q := bits} : Bank).stacks
      (.rewind .query)
      ({s with q := [], sq := bits.reverse ++ s.sq, so := List.replicate bits.length false ++ s.so} : Bank).stacks := by
  induction bits generalizing s with
  | nil =>
    exact .cons (stepPop _ (show loadCode .zero = _ from rfl)) (.nil ..)
  | cons b bs ih =>
    let st : Bank := {s with sq := b :: s.sq, so := false :: s.so}
    have h : StackRuns loadCode (3 * bs.length + 1 + 1 + 1 + 1) .zero
        ({s with q := b :: bs} : Bank).stacks (.rewind .query)
        ({st with q := [], sq := bs.reverse ++ st.sq, so := List.replicate bs.length false ++ st.so} : Bank).stacks :=
      .cons (stepPop _ (show loadCode .zero = _ from rfl))
        (.cons (stepPush _ (show loadCode (.saveZeroQ b) = _ from rfl))
          (.cons (stepPush _ (show loadCode .emitZero = _ from rfl)) (ih st)))
    have rep : List.replicate bs.length false ++ false :: s.so =
        List.replicate (bs.length + 1) false ++ s.so := by
      rw [List.replicate_succ', List.append_assoc]
      rfl
    simpa only [st, rep, List.length_cons, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append, Nat.mul_succ, Nat.add_assoc] using h

end RAMTape.AddressLog

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeAddressLogRestore
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.AddressLog

/-- The four final rewind passes restore the log and deliver the read result. -/
theorem restoreRuns (s : Bank) :
    StackRuns loadCode (2 * (s.sk.length + s.sv.length + s.sm.length + s.so.length) + 4)
      (.rewind .keys) s.stacks .done ({s with
        ks := s.sk.reverse ++ s.ks, vs := s.sv.reverse ++ s.vs,
        marks := s.sm.reverse ++ s.marks, o := s.so.reverse ++ s.o,
        sk := [], sv := [], sm := [], so := []} : Bank).stacks := by
  let k : Bank := {s with ks := s.sk.reverse ++ s.ks, sk := []}
  let v : Bank := {k with vs := s.sv.reverse ++ s.vs, sv := []}
  let m : Bank := {v with marks := s.sm.reverse ++ s.marks, sm := []}
  have run := (((rewindRuns .keys s).trans (rewindRuns .values k)).trans
    (rewindRuns .marks v)).trans (rewindRuns .result m)
  convert run using 1 <;> first | rfl | (dsimp [Rewind.src, Bank.stacks, k, v, m]; omega)

end RAMTape.AddressLog

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeAddressLogValues
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.AddressLog

/-- The matched branch uses five instructions per bit. A miss omits the
push to the result stack and uses four. The final empty test selects the
next record on a miss and starts the log rewind on a match. -/
theorem valueRuns (hit : Bool) (qbits vbits tail : List Bool) (s : Bank)
    (len : qbits.length = vbits.length) :
    StackRuns loadCode ((if hit then 5 else 4) * qbits.length + 1) (.value hit)
      ({s with sq := qbits, vs := vbits ++ tail} : Bank).stacks
      (if hit then .rewind .keys else .record)
      ({s with
          sq := [], vs := tail, q := qbits.reverse ++ s.q, sv := vbits.reverse ++ s.sv,
          so := if hit then vbits.reverse ++ s.so else s.so} : Bank).stacks := by
  induction qbits generalizing s vbits with
  | nil =>
    have hv : vbits = [] := List.length_eq_zero_iff.mp len.symm
    subst vbits
    cases hit <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_nil, Nat.mul_zero,
      Nat.zero_add, List.reverse_nil, List.nil_append] <;> (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_) <;> exact .nil ..
  | cons b qs ih =>
    cases vbits with
    | nil => simp at len
    | cons v vs =>
      have hlen : qs.length = vs.length := by simpa using len
      cases hit
      · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.mul_succ]
        (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
        (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
        (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
        (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
        simpa [Bank.set, Bank.stacks, List.append_assoc] using
          ih vs {s with q := b :: s.q, sv := v :: s.sv} hlen
      · simp only [↓reduceIte, List.length_cons, Nat.mul_succ]
        (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
        (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
        (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
        (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
        (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
        simpa [Bank.set, Bank.stacks, List.append_assoc] using
          ih vs {s with q := b :: s.q, sv := v :: s.sv, so := v :: s.so} hlen

end RAMTape.AddressLog

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeAddressLogStore
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.AddressLog

open BurstRAM BurstRAM.PrivateRAM

private theorem save_run (s : Bank) (q o sk sv : List Bool) (hlen : o.length = q.length) :
    StoreRun (4 * q.length + 1) .readKey {s with q, o, sk, sv}
      .restore {s with q := [], o := [], sk := q.reverse ++ sk, sv := o.reverse ++ sv} := by
  induction q generalizing o sk sv with
  | nil =>
    obtain rfl : o = [] := List.length_eq_zero_iff.mp hlen
    (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
    exact .nil ..
  | cons k q ih =>
    cases o with
    | nil => simp at hlen
    | cons v o =>
      simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc, List.singleton_append]
      (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
      (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
      (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
      (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
      exact ih o (k :: sk) (v :: sv) (Nat.succ.inj hlen)

private theorem restore_run (s : Bank) (sk sv q o ks vs : List Bool) (hlen : sv.length = sk.length) :
    StoreRun (6 * sk.length + 2) .restore {s with q, o, sk, sv, ks, vs}
      .done {s with
        q := sk.reverse ++ q, o := sv.reverse ++ o, ks := sk.reverse ++ ks,
        vs := sv.reverse ++ vs, marks := true :: s.marks, sk := [], sv := []} := by
  induction sk generalizing sv q o ks vs with
  | nil =>
    obtain rfl : sv = [] := List.length_eq_zero_iff.mp hlen
    (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
    (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
    exact .nil ..
  | cons k sk ih =>
    cases sv with
    | nil => simp at hlen
    | cons v sv =>
      simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc, List.singleton_append]
      (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
      (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
      (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
      (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
      (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
      (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
      exact ih sv (k :: q) (v :: o) (k :: ks) (v :: vs) (Nat.succ.inj hlen)

/-- A private store preserves the source words and realizes exactly one cons
of the native newest-first `WriteLog`, in a number of steps independent of
its previous length and of the numerical address. -/
theorem store_run {w : ℕ} (a v : Word w) (log : WriteLog w) :
    StackRuns storeCode (10 * w + 3) .readKey (bank a (wordBits v) log).stacks
      .done (bank a (wordBits v) ((a, v) :: log)).stacks := by
  let s := bank a (wordBits v) log
  have hf := save_run s (wordBits a) (wordBits v) [] [] (by simp)
  have hr := restore_run s (wordBits a).reverse (wordBits v).reverse [] [] (keys log) (values log) (by simp)
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse, length_wordBits] at hf hr
  have run := hf.trans hr
  rw [show (4 * w + 1) + (6 * w + 2) = 10 * w + 3 by omega] at run
  simpa only [s, bank, keys, values, List.flatMap_cons, List.length_cons, List.replicate_succ] using run

end RAMTape.AddressLog

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeWordOperands
section

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.Operand

open RAMTape BurstRAM

variable {A : Type*}

private theorem emitted_length (step : A → Bool → Bool × A) (a : A) (xs : List Bool) :
    (emitted step a xs).1.length = xs.length := by
  induction xs generalizing a with
  | nil => rfl
  | cons _ _ ih => simp [emitted, ih]

private theorem update_stacks (x s t o word : List Bool) (k : ScanPort) :
    Function.update (scanStacks x s t o) k word = match k with
      | .left => scanStacks word s t o
      | .right => scanStacks x word t o
      | .tmp => scanStacks x s word o
      | .out => scanStacks x s t word := by
  funext j; cases k <;> cases j <;> simp [scanStacks]

private theorem clear_run (step : A → Bool → Bool × A) (a : A) (x s t o : List Bool) :
    StackRuns (code step) (o.length + 1) (.clear a) (scanStacks x s t o) (.read a) (scanStacks x s t []) := by
  induction o with
  | nil => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks]); exact .nil ..
  | cons b o ih => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks]); exact ih

private theorem read_run (step : A → Bool → Bool × A) (a : A) (x s t o : List Bool) :
    StackRuns (code step) (3 * x.length + 1) (.read a) (scanStacks x s t o)
      (.restore (emitted step a x).2) (scanStacks [] (x.reverse ++ s) ((emitted step a x).1.reverse ++ t) o) := by
  induction x generalizing a s t with
  | nil => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks]); exact .nil ..
  | cons b x ih =>
    simp only [List.length_cons, Nat.mul_succ, emitted, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
    exact ih _ _ _

private theorem restore_run (step : A → Bool → Bool × A) (a : A) (x s t o : List Bool)
    (hlen : s.length = t.length) :
    StackRuns (code step) (4 * s.length + 1) (.restore a) (scanStacks x s t o)
      (.done a) (scanStacks (s.reverse ++ x) [] [] (t.reverse ++ o)) := by
  induction s generalizing x t o with
  | nil =>
    have ht : t = [] := List.length_eq_zero_iff.mp hlen.symm
    subst t
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
    exact .nil ..
  | cons b s ih =>
    cases t with
    | nil => simp at hlen
    | cons d t =>
      simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
      exact ih _ _ _ (Nat.succ.inj hlen)

/-- The source is preserved, the destination is overwritten, and both
scratch stacks are empty on return. -/
theorem run (step : A → Bool → Bool × A) (a : A) (x old : List Bool) :
    StackRuns (code step) (old.length + 7 * x.length + 3) (.clear a) (scanStacks x [] [] old)
      (.done (emitted step a x).2) (scanStacks x [] [] (emitted step a x).1) := by
  have hc := clear_run step a x [] [] old
  have hr := read_run step a x [] [] []
  simp only [List.append_nil] at hr
  have hs := restore_run step (emitted step a x).2 [] x.reverse (emitted step a x).1.reverse []
    (by simp [emitted_length])
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at hs
  convert (hc.trans hr).trans hs using 1
  omega

private theorem emitted_copy (x : List Bool) : emitted copyBit () x = (x, ()) := by
  induction x <;> simp [emitted, copyBit, *]

theorem copy_run (x old : List Bool) :
    StackRuns (code copyBit) (old.length + 7 * x.length + 3) (.clear ()) (scanStacks x [] [] old)
      (.done ()) (scanStacks x [] [] x) := by simpa [emitted_copy] using run copyBit () x old

private theorem emitted_literal (k : ℕ) (a : Fin (k + 1)) (x : List Bool) :
    value (emitted (literalBit k) a x).1 + 2^x.length * (emitted (literalBit k) a x).2.val = a.val := by
  induction x generalizing a with
  | nil => simp [emitted, value]
  | cons b x ih =>
    have h := ih (literalBit k a b).2
    have hl : (literalBit k a b).1.toNat = a.val % 2 := by
      by_cases hz : a.val % 2 = 1 <;> simp [literalBit, hz]
      omega
    simp only [emitted, value, hl, List.length_cons, pow_succ, Nat.mul_right_comm _ 2 _]
    change _ + _ = a.val / 2 at h
    omega

/-- Load a width-dependent residue of a fixed constant. -/
theorem literal_run {w : ℕ} (k : ℕ) (widthTemplate : Word w) (old : List Bool) :
    ∃ final : Fin (k + 1), StackRuns (code (literalBit k)) (old.length + 7*w + 3)
      (.clear (Fin.last k)) (scanStacks (wordBits widthTemplate) [] [] old) (.done final)
      (scanStacks (wordBits widthTemplate) [] [] (wordBits (Fin.ofNat (2^w) k))) := by
  let x := wordBits widthTemplate
  let a := Fin.last k
  let z := emitted (literalBit k) a x
  have hx : x.length = w := length_wordBits _
  have hz : z.1.length = w := (emitted_length _ _ _).trans hx
  have hv := emitted_literal k a x
  change value z.1 + 2^x.length * z.2.val = k at hv
  have hlo := value_lt z.1
  rw [hz] at hlo
  have he : z.1 = wordBits (Fin.ofNat (2^w) k) := by
    apply eq_of_length_value (by simpa using hz)
    have hm := congrArg (fun n => n % 2^w) hv
    simpa only [value_wordBits, Fin.val_ofNat, hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo] using hm
  refine ⟨z.2, ?_⟩
  have hr := run (literalBit k) a x old
  change StackRuns _ _ (State.clear a) (scanStacks x [] [] old) (State.done z.2) (scanStacks x [] [] z.1) at hr
  simpa only [hx, he] using hr

end TapeWord.Operand

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeWordSimple
section

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord

open RAMTape BurstRAM BurstRAM.PrivateRAM

/-- Unsigned comparison of the operands can branch directly on the final
borrow of the subtraction scan. -/
theorem subScan_borrow {c : Bool} {x y : List Bool} (hlen : x.length = y.length) :
    (subScan c x y).2 = true ↔ value x < value y + c.toNat := by
  have hv := subScan_spec (c := c) hlen
  have hz := value_lt (subScan c x y).1
  rw [length_subScan hlen] at hz
  cases h : (subScan c x y).2 <;> simp only [h, Bool.toNat_false, Bool.toNat_true, Nat.mul_zero,
    Nat.mul_one, Nat.add_zero] at hv <;> simp <;> omega

end TapeWord

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSuccessorEnds
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SuccessorEnds

open TapeWord BurstRAM

variable {K : Type*}

theorem any_zero (xs : List Bool) : xs.any (!·) = decide (value xs + 1 < 2 ^ xs.length) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    have hb := value_lt xs
    rw [List.any_cons, ih]
    apply Bool.eq_iff_iff.mpr
    cases b <;> simp [value, pow_succ] <;> omega

theorem any_one (xs : List Bool) : xs.any id = decide (0 < value xs) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [List.any_cons, ih]
    apply Bool.eq_iff_iff.mpr
    cases b <;> simp [value]

variable [DecidableEq K] (src tmp : K)

private theorem bank_src (s : Stacks K) (x t : List Bool) : bank src tmp s x t src = x := by
  simp [bank]

private theorem bank_tmp (h : src ≠ tmp) (s : Stacks K) (x t : List Bool) :
    bank src tmp s x t tmp = t := by
  simp [bank, Function.update_of_ne (Ne.symm h)]

private theorem write_src (s : Stacks K) (x t v : List Bool) :
    Function.update (bank src tmp s x t) src v = bank src tmp s v t := by
  simp only [bank, Function.update_idem]

private theorem write_tmp (h : src ≠ tmp) (s : Stacks K) (x t v : List Bool) :
    Function.update (bank src tmp s x t) tmp v = bank src tmp s x v := by
  rw [bank, Function.update_comm h, Function.update_idem, bank]

private theorem read_run (h : src ≠ tmp) (s : Stacks K) (x t : List Bool) (o i : Bool) :
    StackRuns (code src tmp) (2 * x.length + 1) (.read o i) (bank src tmp s x t)
      (.restore (o || x.any (!·)) (i || x.any id)) (bank src tmp s [] (x.reverse ++ t)) := by
  induction x generalizing t o i with
  | nil =>
    simp only [List.any_nil, Bool.or_false, List.reverse_nil, List.nil_append]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank_src, bank_tmp _ _ h, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, write_src, write_tmp _ _ h])
    exact .nil ..
  | cons b xs ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.any_cons, id_eq, ← Bool.or_assoc]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank_src, bank_tmp _ _ h, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, write_src, write_tmp _ _ h])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank_src, bank_tmp _ _ h, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, write_src, write_tmp _ _ h])
    exact ih _ _ _

private theorem restore_run (h : src ≠ tmp) (s : Stacks K) (x t : List Bool) (o i : Bool) :
    StackRuns (code src tmp) (2 * t.length + 1) (.restore o i) (bank src tmp s x t)
      (.done o i) (bank src tmp s (t.reverse ++ x) []) := by
  induction t generalizing x with
  | nil =>
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank_src, bank_tmp _ _ h, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, write_src, write_tmp _ _ h])
    exact .nil ..
  | cons b t ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc, List.singleton_append]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank_src, bank_tmp _ _ h, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, write_src, write_tmp _ _ h])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank_src, bank_tmp _ _ h, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, write_src, write_tmp _ _ h])
    exact ih _

/-- The entire bank is restored, including the address. The empty address
returns two false flags, as required for the single-site chain. -/
theorem run (h : src ≠ tmp) (s : Stacks K) (ht : s tmp = []) :
    StackRuns (code src tmp) (4 * (s src).length + 2) (.read false false) s
      (.done (decide (value (s src) + 1 < 2 ^ (s src).length)) (decide (0 < value (s src)))) s := by
  let xs := s src
  have hf := read_run src tmp h s xs [] false false
  have hr := restore_run src tmp h s [] xs.reverse (xs.any (!·)) (xs.any id)
  have hs : bank src tmp s xs [] = s := by
    simp [bank, xs, ← ht]
  simp only [Bool.false_or, List.append_nil, List.length_reverse, List.reverse_reverse, hs] at hf hr
  have hc := hf.trans hr
  rw [any_zero, any_one] at hc
  convert hc using 1
  dsimp [xs]
  omega

theorem word_run {d : ℕ} (h : src ≠ tmp) (s : Stacks K) (v : Word d)
    (hv : s src = wordBits v) (ht : s tmp = []) :
    StackRuns (code src tmp) (4 * d + 2) (.read false false) s
      (.done (decide (v.val + 1 < 2 ^ d)) (decide (0 < v.val))) s := by
  simpa only [hv, length_wordBits, value_wordBits] using run src tmp h s ht

end RAMTape.SuccessorEnds

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeMapWord
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.WordCopy

variable {K : Type} (tmpPort outPort : K)
open Routine

variable [DecidableEq K] {src : K}

private theorem frame_eq (src : K) (s : Stacks K) :
    frame tmpPort outPort src s (s src) (s tmpPort) (s outPort) = s := by
  funext j
  simp only [frame]
  split_ifs <;> subst_vars <;> rfl

private theorem set_src (s : Stacks K) (x tmp buf x' : List Bool) :
    Function.update (frame tmpPort outPort src s x tmp buf) src x' = frame tmpPort outPort src s x' tmp buf := by
  funext j
  by_cases h : j=src <;> simp [frame, h]

private theorem set_tmp (h : src ≠ tmpPort) (s : Stacks K) (x tmp buf tmp' : List Bool) :
    Function.update (frame tmpPort outPort src s x tmp buf) tmpPort tmp' = frame tmpPort outPort src s x tmp' buf := by
  funext j
  by_cases h₁ : j=tmpPort <;> simp [frame, h₁, Ne.symm h]

private theorem set_buf (h : src ≠ outPort) (hd : tmpPort ≠ outPort) (s : Stacks K) (x tmp buf buf' : List Bool) :
    Function.update (frame tmpPort outPort src s x tmp buf) outPort buf' = frame tmpPort outPort src s x tmp buf' := by
  funext j
  by_cases h₁ : j=outPort <;> simp [frame, h₁, Ne.symm h, Ne.symm hd]

private theorem saveBit_runs (f : Bool → Bool) (h₁ : src ≠ tmpPort) (h₂ : src ≠ outPort) (h₃ : tmpPort ≠ outPort)
    (s : Stacks K) (x tmp buf : List Bool) (b : Bool) :
    (saveBit tmpPort outPort f b).Runs 2 (frame tmpPort outPort src s x tmp buf) (frame tmpPort outPort src s x (b::tmp) (f b::buf)) := by
  have hb := runs_push outPort (f b) (frame tmpPort outPort src s x tmp buf)
  have ht := runs_push tmpPort b (frame tmpPort outPort src s x tmp (f b::buf))
  simp only [set_buf _ _ h₂ h₃, set_tmp _ _ h₁, frame, Ne.symm h₁, Ne.symm h₂, Ne.symm h₃,
    ↓reduceIte] at hb ht
  exact hb.followedBy ht

private theorem save_runs (f : Bool → Bool) (h₁ : src ≠ tmpPort) (h₂ : src ≠ outPort) (h₃ : tmpPort ≠ outPort)
    (s : Stacks K) (x tmp buf : List Bool) :
    (save tmpPort outPort f src).Runs (3*x.length+1) (frame tmpPort outPort src s x tmp buf)
      (frame tmpPort outPort src s [] (x.reverse++tmp) ((x.map f).reverse++buf)) := by
  induction x generalizing tmp buf with
  | nil =>
    apply Runs.popLoop_empty
    simp [frame]
  | cons b xs ih =>
    have head : frame tmpPort outPort src s (b::xs) tmp buf src = b::xs := by simp [frame]
    have hbody := saveBit_runs tmpPort outPort f h₁ h₂ h₃ s xs tmp buf b
    have tail := ih (b::tmp) (f b::buf)
    have H := Runs.popLoop_continue src (fun _ => true) (saveBit tmpPort outPort f false) (saveBit tmpPort outPort f true) head rfl
      (by rw [set_src]; cases b <;> exact hbody) tail
    simpa [save, List.reverse_cons, List.append_assoc, Nat.mul_succ, Nat.add_comm, Nat.add_left_comm] using H

private theorem restore_runs (h₁ : src ≠ tmpPort) (s : Stacks K) (x tmp buf : List Bool) :
    (restore tmpPort src).Runs (2*tmp.length+1) (frame tmpPort outPort src s x tmp buf)
      (frame tmpPort outPort src s (tmp.reverse++x) [] buf) := by
  induction tmp generalizing x with
  | nil =>
    apply Runs.popLoop_empty
    simp [frame, Ne.symm h₁]
  | cons b tmp ih =>
    have head : frame tmpPort outPort src s x (b::tmp) buf tmpPort = b::tmp := by simp [frame, Ne.symm h₁]
    have hbody := runs_push src b (frame tmpPort outPort src s x tmp buf)
    rw [set_src] at hbody
    have H := Runs.popLoop_continue tmpPort (fun _ => true) (Routine.push src false)
      (Routine.push src true) head rfl (by
        rw [set_tmp _ _ h₁]
        cases b <;> simpa [frame] using hbody) (ih (b::x))
    simpa [restore, List.reverse_cons, List.append_assoc, Nat.mul_succ, Nat.add_comm, Nat.add_left_comm] using H

/-- Five primitive instructions per source bit and the two empty-stack tests. -/
theorem mapWord_run (f : Bool → Bool) (h₁ : src ≠ tmpPort) (h₂ : src ≠ outPort) (h₃ : tmpPort ≠ outPort) (s : Stacks K)
    (ht : s tmpPort = []) :
    (mapWord tmpPort outPort f src).Runs (5*(s src).length+2) s
      (Function.update s outPort (((s src).map f).reverse ++ s outPort)) := by
  let x := s src
  let b := s outPort
  have ha := save_runs tmpPort outPort f h₁ h₂ h₃ s x [] b
  have hr := restore_runs tmpPort outPort h₁ s [] x.reverse ((x.map f).reverse ++ b)
  simp only [List.append_nil, List.length_reverse, List.reverse_reverse] at ha hr
  have H := ha.followedBy hr
  have hi := frame_eq tmpPort outPort src s
  rw [ht] at hi
  have ho := set_buf tmpPort outPort (src := src) h₂ h₃ s x [] b ((x.map f).reverse ++ b)
  rw [hi] at ho
  rw [hi, ← ho] at H
  rw [show 3*x.length+1+(2*x.length+1) = 5*x.length+2 by omega] at H
  exact H

end RAMTape.WordCopy

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeRecordWord
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.RecordBuffer

theorem appendWord_run {src : Port} (h₁ : src ≠ .temp) (h₂ : src ≠ .reverseBuffer)
    (s : Stacks Port) (ht : s .temp = []) :
    (appendWord src).Runs (5*(s src).length+2) s
      (Function.update s .reverseBuffer ((s src).reverse ++ s .reverseBuffer)) := by
  simpa [appendWord] using WordCopy.mapWord_run .temp .reverseBuffer id h₁ h₂ (by decide) s ht

end RAMTape.RecordBuffer

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSuccessorFields
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SuccessorFields

/-- The physical input tape is the row-major concatenation of fixed-width fields. -/
theorem raw_eq_flatten {α : Type*} {k w : ℕ} (b : Fin (k * w) → α) :
    List.ofFn b = (List.ofFn fun i : Fin k =>
      List.ofFn fun j : Fin w => b (finProdFinEquiv (i, j))).flatten := by
  simpa only [finProdFinEquiv, Equiv.coe_fn_mk, Nat.mul_comm w, Nat.add_comm] using List.ofFn_mul b

/-- Decoding the word array preserves every bit, including for malformed successor messages. -/
theorem raw_eq_flatten_words {k w : ℕ} (b : Fin (k * w) → Bool) :
    List.ofFn b = (List.ofFn fun i : Fin k =>
      BurstRAM.wordBits ((RAMSerialization.arrayBits k w).symm b i)).flatten := by
  rw [raw_eq_flatten]
  congr 1
  apply congrArg List.ofFn
  funext i
  unfold BurstRAM.wordBits
  apply congrArg List.ofFn
  funext j
  simpa only [Equiv.apply_symm_apply] using
    RAMSerialization.arrayBits_at ((RAMSerialization.arrayBits k w).symm b) i j

open RAMLayout

end RAMTape.SuccessorFields

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeRecords
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.RecordBuffer

open BurstRAM RAMSerialization

private theorem putFields_run (js : List (Fin 5)) (s : Stacks Port) (w : ℕ)
    (ht : s .temp = []) (hf : ∀ j ∈ js, (s (.field j)).length = w) :
    (putFields js).Runs (js.length*(5*w+2)+1) s
      (Function.update s .reverseBuffer ((words s js).reverse ++ s .reverseBuffer)) := by
  induction js generalizing s with
  | nil => simpa [putFields, FiniteRoutine.ret, words, FiniteRoutine.Runs, FiniteRoutine.ofRoutine] using Routine.runs_ret s
  | cons j js ih =>
    let mid := Function.update s .reverseBuffer ((s (.field j)).reverse ++ s .reverseBuffer)
    have h₁ : (appendWord (.field j)).Runs (5*w+2) s mid := by
      simpa only [mid, hf j (List.mem_cons_self ..)] using
        appendWord_run (src := .field j) (by simp) (by simp) s ht
    have h₂ := ih mid (by simpa [mid] using ht) (fun i hi => by
      simpa [mid] using hf i (List.mem_cons_of_mem _ hi))
    have he : words mid js = words s js := by simp [words, mid]
    have hh := h₁.followedBy h₂
    rw [he] at hh
    rw [show 5*w+2+(js.length*(5*w+2)+1) = (js.length+1)*(5*w+2)+1 by ring] at hh
    simpa only [putFields, mid, Function.update_self, Function.update_idem, words, List.flatMap_cons,
      List.reverse_append, List.append_assoc, List.length_cons] using hh

/-- Staging canonical record words in the five registers produces precisely
the bits of the paper's physical slot, with no fresh choices. -/
theorem appendRecord_run {w : ℕ} (hw : 2 ≤ w) (record : Option (WordRecord w))
    (s : Stacks Port) (left : List Bool) (hleft : s .remaining = true::left)
    (ht : s .temp = []) (hf : ∀ j, s (.field j) = BurstRAM.wordBits ((recordFormat hw).words record j)) :
    appendRecord.Runs (25*w+12) s
      (emitted s left (List.ofFn ((recordFormat hw).encode record))) := by
  let next := Function.update s Port.remaining left
  have hwords (j : Fin 5) : next (.field j) = BurstRAM.wordBits ((recordFormat hw).words record j) := by
    simpa [next] using hf j
  have h := putFields_run (List.finRange 5) next w (by simpa [next] using ht)
    (fun j _ => by rw [hwords, length_wordBits])
  have he : words next (List.finRange 5) = List.ofFn ((recordFormat hw).encode record) := by
    rw [SuccessorFields.raw_eq_flatten_words, Format.encode, Equiv.symm_apply_apply]
    unfold words
    rw [List.flatMap_def, List.ofFn_eq_map]
    simp only [hwords]
  rw [he] at h
  have hr := Routine.runs_popCase_true Port.remaining (Routine.halt false) (Routine.halt false)
    (putFields (List.finRange 5)).body hleft h
  rw [List.length_finRange, show 5*(5*w+2)+1+1=25*w+12 by ring] at hr
  simpa only [appendRecord, FiniteRoutine.ofRoutine, FiniteRoutine.Runs, emitted, next,
    Function.update_of_ne (by decide : Port.reverseBuffer ≠ Port.remaining)] using hr

end RAMTape.RecordBuffer

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSuccessorRecord
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SuccessorFields

private theorem update_frame (x tmp dst bits : List Bool) (k : CopyPort) :
    Function.update (frame x tmp dst) k bits = match k with
      | .src => frame bits tmp dst
      | .tmp => frame x bits dst
      | .dst => frame x tmp bits := by
  cases k <;> funext j <;> cases j <;> rfl

private theorem read_runs (x tmp dst : List Bool) :
    StackRuns copyCode (2*x.length+1) .read (frame x tmp dst)
      .restore (frame [] (x.reverse ++ tmp) dst) := by
  induction x generalizing tmp with
  | nil => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [frame, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_frame]); exact .nil ..
  | cons b x ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [frame, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_frame])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [frame, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_frame])
    exact ih (b :: tmp)

private theorem restore_runs_C072 (x tmp dst : List Bool) :
    StackRuns copyCode (3*tmp.length+1) .restore (frame x tmp dst)
      .done (frame (tmp.reverse ++ x) [] (tmp.reverse ++ dst)) := by
  induction tmp generalizing x dst with
  | nil => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [frame, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_frame]); exact .nil ..
  | cons b tmp ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [frame, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_frame])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [frame, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_frame])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [frame, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_frame])
    exact ih (b :: x) (b :: dst)

private theorem copy_runs (x dst : List Bool) :
    StackRuns copyCode (5*x.length+2) .read (frame x [] dst) .done (frame x [] (x ++ dst)) := by
  have h := read_runs x [] dst
  rw [List.append_nil] at h
  have h' := restore_runs_C072 [] x.reverse dst
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h'
  rw [show 5*x.length+2 = (2*x.length+1) + (3*x.length+1) by omega]
  exact h.trans h'

/-- Each bit costs two instructions to save it and three to restore and copy it.
The two empty pops finish the scans. Only the destination changes. -/
theorem prependCopy_runs {K : Type} [DecidableEq K] (src dst tmp : K)
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp) (s : Stacks K) (ht : s tmp = []) :
    (prependCopy src dst tmp).Runs (5 * (s src).length + 2) s
      (Function.update s dst (s src ++ s dst)) := by
  have inj : Function.Injective (copyPorts src dst tmp) := by
    intro i j h
    cases i <;> cases j <;> simp_all [copyPorts]
  apply FiniteRoutine.runs_ofStackCode_framed inj (normal := normal) rfl rfl
    (fun q h => by cases q <;> first | rfl | contradiction) (copy_runs (s src) (s dst))
  · intro i
    cases i <;> first | rfl | exact ht
  · intro i
    cases i <;> simp [copyPorts, frame, hsd, hdt.symm, ht]
  · intro i h
    exact Function.update_of_ne (Ne.symm (h .dst)) ..

end RAMTape.SuccessorFields

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamProbeWordLift
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamProbeEmit

open VPVNP RAMTape SuccessorFields SliceArithmetic.CallClear

variable {K : Type} [DecidableEq K]

/-- Bit-exact zero extension. The width of the RAM word affects only the execution time. -/
theorem extendWord_runs (src dst tmp : K) (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp)
    (s : Stacks K) (hs : s tmp = []) :
    (extendWord src dst tmp).Runs ((s dst).length + 5*(s src).length + 4) s
      (Function.update s dst (s src ++ [false])) := by
  let u := Function.update s dst []
  let v := Function.update s dst [false]
  have a := clear_runs dst s
  have b : (FiniteRoutine.ofRoutine (Routine.push dst false)).Runs 1 u v := by
    change (Routine.push dst false).Runs _ _ _
    simpa [u, v, Function.update_idem] using Routine.runs_push dst false u
  have c := prependCopy_runs src dst tmp hsd hst hdt v (by simpa [v, hdt.symm] using hs)
  simpa only [extendWord, u, v, Function.update_of_ne hsd, Function.update_self, Function.update_idem,
    show (s dst).length+1+1+(5*(s src).length+2) = (s dst).length+5*(s src).length+4 by omega] using
      (a.followedBy b).followedBy c

end TeamProbeEmit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamWordAssignments
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamWords

open VPVNP.RAMTape VPVNP.SliceArithmetic.CallClear

variable {K : Type} [DecidableEq K]

/-- A complete copy is linear in the old destination length and source word width. -/
theorem assign_runs (src dst tmp : K) (hd : src ≠ dst) (ht : src ≠ tmp) (dt : dst ≠ tmp)
    (s : Stacks K) (blank : s tmp = []) :
    (assign src dst tmp).Runs ((s dst).length + 5*(s src).length + 3) s
      (Function.update s dst (s src)) := by
  have a := clear_runs dst s
  have b := SuccessorFields.prependCopy_runs src dst tmp hd ht dt (Function.update s dst [])
    (by simpa [dt.symm] using blank)
  simpa only [assign, Function.update_of_ne hd, Function.update_self, Function.update_idem, List.append_nil,
    show (s dst).length + 1 + (5*(s src).length+2) = (s dst).length+5*(s src).length+3 by omega] using
    a.followedBy b

end TeamWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamBurstProbeGuard
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstGuard

open VPVNP RAMTape BurstRAM TapeWord

private theorem subtract_column (b q c : Bool) (x y : ℕ) :
    q.toNat + 2*x + b.toNat ≤ c.toNat + 2*y ↔ x + (subBit b c q).2.toNat ≤ y := by
  cases b <;> cases q <;> cases c <;> simp [subBit] <;> omega

private theorem add_column (k z a q : Bool) (x y limit : ℕ) :
    a.toNat + 2*x + (q.toNat + 2*y) + k.toNat + z.toNat ≤ limit*2 ↔
      x + y + (addBit k a q).2.toNat + (z || (addBit k a q).1).toNat ≤ limit := by
  cases k <;> cases z <;> cases a <;> cases q <;> simp [addBit] <;> omega

private theorem test_cons (f : Flags) (a q c : Bool) («as» qs cs : List Bool) :
    test f (a :: «as») (q :: qs) (c :: cs) ↔ test (next f a q c) «as» qs cs := by
  simp only [test, next, value, List.length_cons, pow_succ, subtract_column, add_column]

private theorem ok_nil (f : Flags) : ok f = decide (test f [] [] []) := by
  obtain ⟨a,b,c⟩ := f
  cases a <;> cases b <;> cases c <;> decide

private theorem write_address (s : Stacks Port) («as» qs cs fs bits : List Bool) :
    Function.update (frame s «as» qs cs fs) .addressCopy bits = frame s bits qs cs fs := by
  funext i; cases i <;> rfl

private theorem write_length (s : Stacks Port) («as» qs cs fs bits : List Bool) :
    Function.update (frame s «as» qs cs fs) .lengthCopy bits = frame s «as» bits cs fs := by
  funext i; cases i <;> rfl

private theorem write_cap (s : Stacks Port) («as» qs cs fs bits : List Bool) :
    Function.update (frame s «as» qs cs fs) .capCopy bits = frame s «as» qs bits fs := by
  funext i; cases i <;> rfl

private theorem write_flag (s : Stacks Port) («as» qs cs fs bits : List Bool) :
    Function.update (frame s «as» qs cs fs) .flag bits = frame s «as» qs cs bits := by
  funext i; cases i <;> rfl

private theorem read_runs (s : Stacks Port) (flags : List Bool) (f : Flags) («as» qs cs : List Bool)
    (hq : «as».length = qs.length) (hc : «as».length = cs.length) :
    StackRuns readCopies.standalone (3*«as».length+2) (some (.address f)) (frame s «as» qs cs flags)
      none (frame s [] [] [] (decide (test f «as» qs cs) :: flags)) := by
  induction «as» generalizing f qs cs with
  | nil =>
    cases qs <;> cases cs <;> simp_all only [List.length_cons, List.length_nil, Nat.zero_ne_add_one]
    refine .cons (.pop rfl) (.cons (.push rfl) ?_)
    simp only [frame, write_address, write_flag, List.tail_nil, ok_nil]
    exact .nil ..
  | cons a «as» ih =>
    cases qs with
    | nil => simp at hq
    | cons q qs =>
      cases cs with
      | nil => simp at hc
      | cons c cs =>
        rw [List.length_cons, show 3*(«as».length+1)+2 = ((3*«as».length+2)+1)+1+1 by omega]
        refine .cons (.pop rfl) (.cons (.pop rfl) (.cons (.pop rfl) ?_))
        simp only [frame, write_address, write_length, write_cap, List.head?_cons, List.tail_cons, Option.elim_some]
        simpa only [test_cons] using ih (next f a q c) qs cs (Nat.succ.inj hq) (Nat.succ.inj hc)

/-- The complete physical guard costs exactly eighteen instructions per bit and eight
instructions for empty scans and the verdict. The sole change to the bank is the new flag. -/
theorem runs {w : ℕ} (a q c : Word w) (s : Stacks Port) (h : Ready a q c s) :
    program.Runs (18*w+8) s
      (Function.update s .flag (decide (q.val ≤ c.val ∧ a.val+q.val ≤ 2^w) :: s .flag)) := by
  let «as» := wordBits a
  let qs := wordBits q
  let cs := wordBits c
  let fs := s .flag
  have clean : frame s [] [] [] fs = s := by
    funext i; cases i <;> first | rfl | exact h.addressCopy.symm | exact h.lengthCopy.symm | exact h.capCopy.symm
  have h1 := SuccessorFields.prependCopy_runs Port.address .addressCopy .temp (by decide) (by decide)
    (by decide) (frame s [] [] [] fs) h.temp
  have h2 := SuccessorFields.prependCopy_runs Port.length .lengthCopy .temp (by decide) (by decide)
    (by decide) (frame s «as» [] [] fs) h.temp
  have h3 := SuccessorFields.prependCopy_runs Port.cap .capCopy .temp (by decide) (by decide)
    (by decide) (frame s «as» qs [] fs) h.temp
  simp only [frame, write_address, h.address, length_wordBits, List.append_nil] at h1
  simp only [frame, write_length, h.length, length_wordBits, List.append_nil] at h2
  simp only [frame, write_cap, h.cap, length_wordBits, List.append_nil] at h3
  have h4 := read_runs s fs initial «as» qs cs (by simp [«as», qs]) (by simp [«as», cs])
  have he : test initial «as» qs cs ↔ q.val ≤ c.val ∧ a.val+q.val ≤ 2^w := by
    simp [test, initial, «as», qs, cs, value_wordBits]
  have h4' : (FiniteRoutine.ofRoutine readCopies).Runs (3*w+2) (frame s «as» qs cs fs)
      (frame s [] [] [] (decide (q.val ≤ c.val ∧ a.val+q.val ≤ 2^w) :: fs)) := by
    change StackRuns readCopies.standalone (3*w+2) (some (.address initial)) _ none _
    simpa only [«as», length_wordBits, he] using h4
  have all := ((h1.followedBy h2).followedBy h3).followedBy h4'
  rw [← write_flag s [] [] [] fs (decide (q.val ≤ c.val ∧ a.val+q.val ≤ 2^w) :: fs), clean] at all
  simpa only [program, show 5*w+2+(5*w+2)+(5*w+2)+(3*w+2) = 18*w+8 by omega] using all

end TeamBurstGuard

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortRowAddressUnary
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRowAddress.Unary

open TapeWord

private theorem set_raw (xs out tmp v : List Bool) (p : Port) :
    Function.update (raw xs out tmp) p v = match p with
      | .bits => raw v out tmp
      | .out => raw xs v tmp
      | .tmp => raw xs out v := by
  cases p <;> funext k <;> cases k <;> rfl

private theorem double_runs (b : Bool) (xs : List Bool) (n k : ℕ) :
    StackRuns code (3*n+1) (.double b) (bank xs n k) (.restore b) (bank xs 0 (k+2*n)) := by
  change StackRuns code _ _ (raw xs _ _) _ (raw xs _ _)
  induction n generalizing k with
  | zero => simp only [Nat.mul_zero, Nat.add_zero]; ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [raw, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_raw]); exact .nil ..
  | succ n ih =>
    simp only [Nat.mul_succ]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [raw, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_raw])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [raw, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_raw])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [raw, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_raw])
    simpa only [List.replicate_zero, List.replicate_succ, show k + (2*n+2) = (k+1+1)+2*n by omega]
      using ih (k+1+1)

private theorem restore_runs (b : Bool) (xs : List Bool) (n k : ℕ) :
    StackRuns code (2*k+1) (.restore b) (bank xs n k) (if b then .extra else .read)
      (bank xs (n+k) 0) := by
  change StackRuns code _ _ (raw xs _ _) _ (raw xs _ _)
  induction k generalizing n with
  | zero => simp only [Nat.mul_zero, Nat.add_zero]; ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [raw, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_raw]); exact .nil ..
  | succ k ih =>
    simp only [Nat.mul_succ]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [raw, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_raw])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [raw, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_raw])
    simpa only [List.replicate_zero, List.replicate_succ, show n+(k+1) = (n+1)+k by omega] using ih (n+1)

private theorem scan (xs : List Bool) (n : ℕ) : ∃ t, t + 7*n ≤ 7*eval xs n + 4*xs.length+1 ∧
    StackRuns code t .read (bank xs n 0) .done (bank [] (eval xs n) 0) := by
  induction xs generalizing n with
  | nil =>
    refine ⟨1, by simp [eval]; omega, ?_⟩
    change StackRuns code 1 _ (raw [] _ _) _ (raw [] _ _)
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [raw, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_raw])
    exact .nil ..
  | cons b xs ih =>
    obtain ⟨t, ht, tail⟩ := ih (2*n+b.toNat)
    have hd := double_runs b xs n 0
    have hr := restore_runs b xs 0 (2*n)
    simp only [Nat.zero_add] at hd hr
    have start : StackRuns code 1 .read (bank (b :: xs) n 0) (.double b) (bank xs n 0) := by
      change StackRuns code 1 _ (raw _ _ _) _ (raw _ _ _)
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [raw, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_raw])
      exact .nil ..
    have endStep : StackRuns code b.toNat (if b then .extra else .read)
        (bank xs (2*n) 0) .read (bank xs (2*n+b.toNat) 0) := by
      cases b with
      | false => exact .nil ..
      | true =>
        change StackRuns code 1 _ (raw _ _ _) _ (raw _ _ _)
        ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [raw, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_raw])
        exact .nil ..
    refine ⟨_, ?_, (((start.trans hd).trans hr).trans endStep).trans tail⟩
    simp only [eval, List.foldl_cons, List.length_cons] at ht ⊢
    cases b <;> simp_all only [Bool.toNat_false, Bool.toNat_true] <;> omega

private theorem eval_value (xs : List Bool) (n : ℕ) :
    eval xs n = value xs.reverse + 2^xs.length*n := by
  induction xs generalizing n with
  | nil => simp [eval, value]
  | cons b xs ih =>
    change eval xs (2*n+b.toNat) = _
    rw [ih, List.reverse_cons, value_append, List.length_reverse, List.length_cons, pow_succ]
    simp only [value, Nat.mul_zero, Nat.add_zero]
    ring

/-- The accumulator doubles once per bit. Charging each old unary mark to a newly
created mark bounds the total number of stack steps linearly in the final offset. -/
theorem runs (xs : List Bool) : ∃ t ≤ 7*value xs + 4*xs.length+1,
    routine.Runs t (bank xs.reverse 0 0) (bank [] (value xs) 0) := by
  obtain ⟨t, ht, run⟩ := scan xs.reverse 0
  simp only [eval_value, List.reverse_reverse, Nat.mul_zero, Nat.add_zero, List.length_reverse] at ht run
  refine ⟨t, ht, ?_⟩
  exact FiniteRoutine.runs_ofStackCode_framed Function.injective_id rfl rfl
    (fun q h => by simp only [beq_iff_eq] at h; subst q; rfl) run (fun _ => rfl) (fun _ => rfl)
    (fun k h => (h k rfl).elim)

end RAMTape.SortRowAddress.Unary

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeISAOperand
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open TapeWord BurstRAM

variable {r k w : ℕ}

theorem copyPorts_injective {src dst : Port r k} (hd : src ≠ dst) (hs : copySafe src)
    (ht : copySafe dst) : Function.Injective (copyPorts src dst) := by
  obtain ⟨hs₁, hs₂⟩ := hs
  obtain ⟨ht₁, ht₂⟩ := ht
  have hw : (Port.work 14 : Port r k) ≠ .work 15 := fun he => (by decide : (14 : Fin 16) ≠ 15) (Port.work.inj he)
  intro i j he
  cases i <;> cases j <;> simp_all [copyPorts]

private theorem install_copy {src dst : Port r k} (hd : src ≠ dst) (hs : copySafe src) (ht : copySafe dst)
    (s : Stacks (Port r k)) (h14 : s (.work 14) = []) (h15 : s (.work 15) = []) (out : List Bool) :
    installStacks (copyPorts src dst) s (scanStacks (s src) [] [] out) = Function.update s dst out := by
  have hp := copyPorts_injective hd hs ht
  funext j
  by_cases h : ∃ i, copyPorts src dst i = j
  · obtain ⟨i, rfl⟩ := h
    rw [installStacks_at hp]
    cases i <;> simp [copyPorts, scanStacks, Function.update, hd, Ne.symm ht.1, Ne.symm ht.2, h14, h15]
  · have hj : j ≠ dst := fun he => h ⟨.out, he.symm⟩
    rw [installStacks_outside _ _ (not_exists.mp h), Function.update_of_ne hj]

private theorem operandReturn_halts {A : Type} (step : A → Bool → Bool × A) :
    ∀ q, operandReturn q = true → ((Operand.code step) q).returns = true := by
  intro q h
  cases q <;> simp_all [operandReturn, Operand.code]

theorem loadOperand_runs {src dst : Port r k} (hd : src ≠ dst) (hs : copySafe src) (ht : copySafe dst)
    (s : Stacks (Port r k)) (h14 : s (.work 14) = []) (h15 : s (.work 15) = []) :
    (loadOperand src dst).Runs ((s dst).length + 7 * (s src).length + 3) s (Function.update s dst (s src)) := by
  have h := FiniteRoutine.runs_ofStackCode (copyPorts_injective hd hs ht) (normal := operandReturn)
    rfl rfl (operandReturn_halts _) s (Operand.copy_run (s src) (s dst))
  rwa [install_copy hd hs ht s h14 h15, Function.update_eq_self, install_copy hd hs ht s h14 h15] at h

theorem clearPort_runs (i : Port r k) (s : Stacks (Port r k)) :
    (clearPort i).Runs ((s i).length + 1) s (Function.update s i []) := by
  suffices h : ∀ xs (t : Stacks (Port r k)), t i = xs →
      (clearPort i).Runs (xs.length + 1) t (Function.update t i []) by exact h _ s rfl
  intro xs
  induction xs with
  | nil =>
    intro t he
    have hs := StackStep.pop (s := t) (code := (clearPort i).body.standalone)
      (q := some (clearPort i).body.entry)
      (show (clearPort i).body.standalone (some (clearPort i).body.entry) =
          .pop i (fun b => b.map fun _ => ()) from rfl)
    rw [he] at hs
    exact .cons hs (.nil ..)
  | cons b xs ih =>
    intro t he
    have hs := StackStep.pop (s := t) (code := (clearPort i).body.standalone)
      (q := some (clearPort i).body.entry)
      (show (clearPort i).body.standalone (some (clearPort i).body.entry) =
          .pop i (fun b => b.map fun _ => ()) from rfl)
    rw [he] at hs
    have hr := ih (Function.update t i xs) (Function.update_self ..)
    rw [Function.update_idem] at hr
    exact .cons hs hr

theorem loadLiteral_run (n : ℕ) (dst : Fin r) (pub : Fin k → Word w) (persist : Word w)
    (reg : Fin r → Word w) (log : PrivateRAM.WriteLog w) :
    (loadLiteral n dst).Runs (8*w+3) (bank pub persist reg log)
      (bank pub persist (Function.update reg dst (Fin.ofNat (2^w) n)) log) := by
  let s := bank pub persist reg log
  obtain ⟨exit, h⟩ := Operand.literal_run n persist (s (.reg dst))
  have hd : (Port.persistent : Port r k) ≠ .reg dst := by simp
  have hs : copySafe (Port.persistent : Port r k) := by simp [copySafe]
  have ht : copySafe (Port.reg dst : Port r k) := by simp [copySafe]
  have hr := FiniteRoutine.runs_ofStackCode (copyPorts_injective hd hs ht) (normal := operandReturn)
    rfl (exit := .done exit) rfl (operandReturn_halts _) s h
  change (loadLiteral n dst).Runs ((s (.reg dst)).length + 7*w+3)
    (installStacks (copyPorts .persistent (.reg dst)) s (scanStacks (s .persistent) [] [] (s (.reg dst))))
    (installStacks (copyPorts .persistent (.reg dst)) s (scanStacks (s .persistent) [] [] (wordBits (Fin.ofNat _ n)))) at hr
  rw [install_copy hd hs ht s rfl rfl, Function.update_eq_self, install_copy hd hs ht s rfl rfl] at hr
  dsimp only [s] at hr
  rw [bank_updateReg] at hr
  convert hr using 1
  change 8*w+3 = (wordBits (reg dst)).length + 7*w+3
  rw [length_wordBits]
  omega

end RAMTape.ISA

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeWordComparison
section

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.Comparison

open RAMTape BurstRAM

private theorem eq_flag (c : Bool) (xs ys : List Bool) (hlen : xs.length = ys.length) :
    (TapeWord.scan Op.eq.step c xs ys).2 = (c && decide (xs = ys)) := by
  induction xs generalizing c ys with
  | nil =>
    have hnil : ys = [] := List.length_eq_zero_iff.mp hlen.symm
    subst ys
    simp [TapeWord.scan]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      rw [TapeWord.scan, ih _ ys (Nat.succ.inj hlen)]
      cases x <;> cases y <;> simp [Op.step]

private theorem flag {w : ℕ} (op : Op) (a b : Word w) :
    (TapeWord.scan op.step op.initial (wordBits a) (wordBits b)).2 = op.eval a b := by
  have hlen : (wordBits a).length = (wordBits b).length := by simp
  cases op with
  | eq =>
    have he : wordBits a = wordBits b ↔ a = b := by
      refine ⟨fun h => Fin.ext ?_, congrArg wordBits⟩
      simpa only [value_wordBits] using congrArg value h
    simp [eq_flag _ _ _ hlen, Op.initial, Op.eval, he]
  | lt =>
    apply Bool.eq_iff_iff.mpr
    change (subScan false (wordBits a) (wordBits b)).2 = true ↔ decide (a.val < b.val) = true
    simpa only [value_wordBits, Bool.toNat_false, Nat.add_zero, decide_eq_true_eq] using
      subScan_borrow (c := false) hlen

private theorem install_id (base small : Stacks ScanPort) : installStacks id base small = small := by
  funext i
  exact installStacks_at Function.injective_id base small i

private theorem drain (op : Op) (f : Bool) (out : List Bool) :
    StackRuns (code op) (out.length + 1) (.scan (.done f)) (scanStacks [] [] [] out)
      (.done f) (scanStacks [] [] [] []) := by
  have updateOut (x y : List Bool) : Function.update (scanStacks [] [] [] x) .out y =
      scanStacks [] [] [] y := by funext p; cases p <;> simp [scanStacks]
  induction out with
  | nil =>
    refine .cons (.pop rfl) ?_
    simp only [scanStacks, List.head?_nil, List.tail_nil, Option.elim_none, updateOut]
    exact .nil ..
  | cons b out ih =>
    refine .cons (.pop rfl) ?_
    simp only [scanStacks, List.head?_cons, List.tail_cons, Option.elim_some, updateOut]
    exact ih

/-- From two operand copies, return the exact conditional-jump decision and
empty all four ports in a width-independent control. -/
theorem word_run {w : ℕ} (op : Op) (a b : Word w) :
    StackRuns (code op) (6 * w + 3) (.scan (.left op.initial))
      (scanStacks (wordBits a) (wordBits b) [] [])
      (.done (op.eval a b)) (scanStacks [] [] [] []) := by
  have hlen : (wordBits a).length = (wordBits b).length := by simp
  let u := TapeWord.scan op.step op.initial (wordBits a) (wordBits b)
  have hs := scanRuns op.step op.initial (wordBits a) (wordBits b) [] hlen
  have rows (q : ScanState) (h : (scanCode op.step q).returns = false) :
      code op (.scan q) = (scanCode op.step q).rename id State.scan := by
    cases q <;> first | rfl | contradiction
  have run := hs.lift id Function.injective_id State.scan (fun _ => []) rows
  simp only [install_id, length_wordBits, List.append_nil, flag] at run
  have hw : u.1.length = w := (length_scan op.step op.initial _ _ hlen).trans (length_wordBits a)
  have clear := drain op (op.eval a b) u.1
  rw [hw] at clear
  convert run.trans clear using 1
  omega

end TapeWord.Comparison

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeISAComparison
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open TapeWord BurstRAM PrivateRAM

variable {r k w : ℕ}

private theorem comparisonPorts_injective : Function.Injective (comparisonPorts (r := r) (k := k)) := by
  intro i j h
  cases i <;> cases j <;> first | rfl | exact False.elim (of_decide_eq_false rfl (Port.work.inj h))

theorem compareRegs_run (op : Comparison.Op) (x y : Fin r) (pub : Fin k → Word w)
    (persistent : Word w) (reg : Fin r → Word w) (log : WriteLog w) :
    (compareRegs op x y).Runs (20 * w + 10) (bank pub persistent reg log)
      (Function.update (bank pub persistent reg log) (.work 0) [op.eval (reg x) (reg y)]) := by
  let s := bank pub persistent reg log
  let s₁ := Function.update s (.work 0) (wordBits (reg x))
  let s₂ := Function.update s₁ (.work 1) (wordBits (reg y))
  have hx : (loadOperand (.reg x) (.work 0)).Runs (7*w+3) s s₁ := by
    simpa only [s, s₁, bank, List.length_nil, Nat.zero_add, length_wordBits] using
      loadOperand_runs (src := .reg x) (dst := .work 0) (by simp)
        (by simp [copySafe]) (by simp [copySafe]) s rfl rfl
  have hy : (loadOperand (.reg y) (.work 1)).Runs (7*w+3) s₁ s₂ := by
    have h := loadOperand_runs (src := .reg y) (dst := .work 1) (by simp)
      (by simp [copySafe]) (by simp [copySafe]) s₁ (by rfl) (by rfl)
    change (loadOperand _ _).Runs (0 + 7 * (wordBits (reg y)).length + 3) s₁ s₂ at h
    simpa only [length_wordBits, Nat.zero_add] using h
  let kernel := testRoutine (r := r) (k := k) op
  let flag := op.eval (reg x) (reg y)
  have rows (q : Comparison.State) (hq : (Comparison.code op q).returns = false) :
      kernel.body.standalone (some q) = (Comparison.code op q).rename comparisonPorts some := by
    cases q with
    | scan => rfl
    | done => contradiction
  have scan := (Comparison.word_run op (reg x) (reg y)).lift comparisonPorts
    comparisonPorts_injective some s rows
  have hin : installStacks comparisonPorts s (scanStacks (wordBits (reg x)) (wordBits (reg y)) [] []) =
      s₂ := by
    apply installStacks_frame comparisonPorts_injective
    · intro i
      cases i <;> rfl
    · intro j hj
      exact (Function.update_of_ne (Ne.symm (hj .right)) ..).trans
        (Function.update_of_ne (Ne.symm (hj .left)) ..)
  have hout : installStacks comparisonPorts s (scanStacks [] [] [] []) = s :=
    installStacks_eq comparisonPorts_injective s _ (fun i => by cases i <;> rfl)
  rw [hin, hout] at scan
  have push : StackRuns kernel.body.standalone 1 (some (.done flag)) s none
      (Function.update s (.work 0) [flag]) := .cons (.push rfl) (.nil ..)
  have test : kernel.Runs ((6*w+3)+1) s₂ (Function.update s (.work 0) [flag]) := scan.trans push
  rw [show 20 * w + 10 = (7*w+3 + (7*w+3)) + ((6*w+3)+1) by omega]
  exact FiniteRoutine.Runs.followedBy (FiniteRoutine.Runs.followedBy hx hy) test

end RAMTape.ISA

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeWordISAClear
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

variable {r k : ℕ}

theorem clearList_runs (ks : List (Port r k)) (s : Stacks (Port r k)) (bound : ℕ)
    (h : ∀ i ∈ ks, (s i).length ≤ bound) :
    ∃ n ≤ ks.length * (bound + 1) + 1, (clearList ks).Runs n s (cleared ks s) := by
  induction ks generalizing s with
  | nil =>
    have he : cleared [] s = s := by funext i; simp [cleared]
    exact ⟨1, by simp, he.symm ▸ Routine.runs_ret s⟩
  | cons k ks ih =>
    obtain ⟨t, ht, run⟩ := ih (Function.update s k []) (by
      intro i hi
      by_cases he : i = k
      · simp [he]
      · simpa [Function.update_of_ne he] using h i (List.mem_cons_of_mem _ hi))
    have he : cleared ks (Function.update s k []) = cleared (k :: ks) s := by
      funext i
      by_cases hk : i = k <;> by_cases hi : i ∈ ks <;> simp [cleared, hk, hi]
    rw [he] at run
    refine ⟨(s k).length + 1 + t, ?_, (clearPort_runs k s).followedBy run⟩
    have hh := h k (by simp)
    simp only [List.length_cons, Nat.succ_mul]
    omega

end RAMTape.ISA

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeAddressLogLoad
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.AddressLog

open BurstRAM BurstRAM.PrivateRAM

variable {w : ℕ}

theorem scanSplit_append (a : Word w) (log : WriteLog w) :
    (scanSplit a log).1 ++ (scanSplit a log).2 = log := by
  induction log with
  | nil => rfl
  | cons e tail ih =>
    obtain ⟨k, v⟩ := e
    by_cases h : a = k <;> simp [scanSplit, h, ih]

private theorem bit_comparison (a k : Word w) :
    (wordBits a == wordBits k) = decide (a = k) := by
  by_cases h : a = k
  · simp [h]
  · have hn : wordBits a ≠ wordBits k := fun eq => h ((RAMSerialization.wordBits w).injective
      (List.ofFn_injective eq))
    simp [h, hn]

private theorem zero_bits : wordBits (0 : Word w) = List.replicate w false := by
  rw [wordBits, ← List.ofFn_const]
  exact congrArg List.ofFn (funext RAMSerialization.wordBits_zero)

/-- One occupancy pop and push, one width-driven comparison, and one value scan. -/
private theorem entryRun (a k v : Word w) (tail : WriteLog w) (s : Bank) :
    StackRuns loadCode (if a = k then 9 * w + 4 else 8 * w + 4)
      .record (start a ((k,v) :: tail) s).stacks
      (if a = k then .rewind .keys else .record) (afterEntry a k v tail s).stacks := by
  let st : Bank := {start a tail s with sm := true :: s.sm, vs := wordBits v ++ values tail}
  have key := keyRuns true (wordBits a) (wordBits k) (keys tail) st (by simp)
  simp only [length_wordBits, Bool.true_and, bit_comparison, st, start, List.append_nil] at key
  let mid : Bank := {st with q := [], ks := keys tail, sk := (wordBits k).reverse ++ s.sk}
  have val := valueRuns (decide (a = k)) (wordBits a).reverse (wordBits v) (values tail) mid (by simp)
  simp only [List.length_reverse, length_wordBits, List.reverse_reverse, mid, st, start, List.append_nil,
    decide_eq_true_eq] at val
  have pair := key.trans val
  have full : StackRuns loadCode ((4 * w + 1 + ((if a = k then 5 else 4) * w + 1)) + 1 + 1)
      .record (start a ((k,v) :: tail) s).stacks
      (if a = k then .rewind .keys else .record) (afterEntry a k v tail s).stacks :=
    .cons (stepPop _ (show loadCode .record = _ from rfl))
      (.cons (stepPush _ (show loadCode .saveMark = _ from rfl)) pair)
  convert full using 1
  split <;> omega

private theorem seekRun (a : Word w) (log : WriteLog w) (s : Bank) :
    StackRuns loadCode (seekCost a log) .record (start a log s).stacks
      (.rewind .keys) (finish a log s).stacks := by
  induction log generalizing s with
  | nil =>
    let st := start a [] s
    have z := zeroRuns (wordBits a) st
    simp only [st, start, length_wordBits, List.append_nil] at z
    let mid : Bank := {st with q := [], sq := (wordBits a).reverse, so := List.replicate w false}
    have restore := rewindRuns .query mid
    change StackRuns loadCode (2 * (wordBits a).reverse.length + 1) (.rewind .query) mid.stacks
      (.rewind .keys) ({mid with sq := [], q := (wordBits a).reverse.reverse ++ []} : Bank).stacks at restore
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse, length_wordBits] at restore
    have run : StackRuns loadCode ((3 * w + 1 + (2 * w + 1)) + 1) .record st.stacks
        (.rewind .keys) ({mid with sq := [], q := wordBits a} : Bank).stacks :=
      .cons (stepPop _ (show loadCode .record = _ from rfl)) (z.trans restore)
    rw [show 3 * w + 1 + (2 * w + 1) + 1 = 5 * w + 3 by omega] at run
    simpa [st, mid, start, finish, scanSplit, keys, values, zero_bits, seekCost] using run
  | cons e tail ih =>
    obtain ⟨k,v⟩ := e
    have one := entryRun a k v tail s
    by_cases hit : a = k
    · simp only [hit, ↓reduceIte] at one
      simpa [hit, finish, scanSplit, seekCost, afterEntry, start, advanced, keys, values,
        WriteLog.memory_cons] using one
    · simp only [hit, ↓reduceIte, afterEntry] at one
      have run := one.trans (ih (advanced s k v))
      simp only [finish, scanSplit, hit, ↓reduceIte, WriteLog.memory_cons,
        Function.update_of_ne hit, keys, values, List.flatMap_cons, List.reverse_append,
        List.append_assoc, advanced, List.length_cons, List.replicate_succ', List.singleton_append,
        seekCost] at run ⊢
      exact run

private theorem length_keys (log : WriteLog w) : (keys log).length = log.length * w := by
  induction log with
  | nil => simp [keys]
  | cons e log ih => simp [keys, List.length_flatMap, Nat.succ_mul] at ih ⊢; omega

private theorem length_values (log : WriteLog w) : (values log).length = log.length * w := by
  induction log with
  | nil => simp [values]
  | cons e log ih => simp [values, List.length_flatMap, Nat.succ_mul] at ih ⊢; omega

/-- A lookup preserves the query and the full log, clears its work stacks,
and prepends the encoded result to the output port. -/
theorem load_run (a : Word w) (out : List Bool) (log : WriteLog w) :
    StackRuns loadCode (loadCost a log) .record (bank a out log).stacks
      .done (bank a (wordBits (WriteLog.memory log a) ++ out) log).stacks := by
  let s := bank a out log
  have seek := seekRun a log s
  have restore := restoreRuns (finish a log s)
  have hkeys := congrArg keys (scanSplit_append a log)
  have hvalues := congrArg values (scanSplit_append a log)
  have hlen := congrArg List.length (scanSplit_append a log)
  simp only [keys, List.flatMap_append] at hkeys
  simp only [values, List.flatMap_append] at hvalues
  simp only [List.length_append] at hlen
  have run := seek.trans restore
  simp only [s, bank, start, finish, loadCost, List.append_nil, List.length_reverse,
    List.length_replicate, length_wordBits, length_keys, length_values, List.reverse_reverse,
    List.reverse_replicate, ← List.replicate_add, hlen] at run ⊢
  simpa only [keys, values, hkeys, hvalues] using run

private theorem seekCost_le (a : Word w) (log : WriteLog w) :
    seekCost a log ≤ (9 * w + 4) * log.length + (5 * w + 3) := by
  induction log with
  | nil => simp [seekCost]
  | cons e log ih =>
    obtain ⟨k,v⟩ := e
    by_cases hit : a = k <;> simp [hit, seekCost, Nat.mul_succ] <;> omega

/-- The time bound is linear in the length of the encoded log. -/
theorem loadCost_le (a : Word w) (log : WriteLog w) :
    loadCost a log ≤ (13 * w + 6) * log.length + (7 * w + 7) := by
  have hs := seekCost_le a log
  have he := congrArg List.length (scanSplit_append a log)
  simp only [List.length_append] at he
  have hn : (scanSplit a log).1.length ≤ log.length := by omega
  have hw := Nat.mul_le_mul_right w hn
  dsimp [loadCost]
  rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm w log.length] at hs ⊢
  omega

end RAMTape.AddressLog

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapePrivateISAKernels
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM

variable {w r k : ℕ}

theorem logLoad_run (pub : Fin k → Word w) (s : Word w) (reg : Fin r → Word w) (log : WriteLog w)
    (a : Word w) :
    logLoad.Runs (AddressLog.loadCost a log) (stagedBank pub s reg log (wordBits a) [])
      (stagedBank pub s reg log (wordBits a) (wordBits (WriteLog.memory log a))) := by
  have run := FiniteRoutine.runs_ofStackCode logPort_injective
    (normal := fun q : AddressLog.State => decide (q = .done)) rfl rfl
    (fun q h => by obtain rfl := of_decide_eq_true h; rfl) (bank pub s reg log)
    (AddressLog.load_run a [] log)
  simpa only [logLoad, install_logBank, List.append_nil] using run

theorem logStore_run (pub : Fin k → Word w) (s : Word w) (reg : Fin r → Word w) (log : WriteLog w)
    (a v : Word w) :
    logStore.Runs (10 * w + 3) (stagedBank pub s reg log (wordBits a) (wordBits v))
      (stagedBank pub s reg ((a, v) :: log) (wordBits a) (wordBits v)) := by
  have run := FiniteRoutine.runs_ofStackCode logPort_injective
    (normal := fun q : AddressLog.StoreState => decide (q = .done)) rfl rfl
    (fun q h => by obtain rfl := of_decide_eq_true h; rfl) (bank pub s reg log)
    (AddressLog.store_run a v log)
  simpa only [logStore, install_logBank] using run

end RAMTape.ISA

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapePrivateISALoad
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM

variable {r k w p : ℕ}

theorem loadPrivate_run (dst addr : Fin r) (pub : Fin k → Word w) (s : Word w)
    (reg : Fin r → Word w) (log : WriteLog w) :
    (loadPrivate dst addr).Runs (17*w + 8 + AddressLog.loadCost (reg addr) log)
      (bank pub s reg log) (bank pub s (Function.update reg dst (WriteLog.memory log (reg addr))) log) := by
  let a := reg addr
  let v := WriteLog.memory log a
  let reg' := Function.update reg dst v
  let stage := stagedBank pub s reg log
  let post := stagedBank pub s reg' log
  have address : (loadOperand (.reg addr) (.logPort .query)).Runs (7*w+3)
      (stage [] []) (stage (wordBits a) []) := by
    have h := loadOperand_runs (src := .reg addr) (dst := .logPort .query)
      (by simp) (by simp [copySafe]) (by simp [copySafe]) (stage [] []) rfl rfl
    change (loadOperand _ _).Runs (0 + 7*(wordBits a).length + 3) _
      (Function.update (stagedBank pub s reg log [] []) (.logPort .query) (wordBits a)) at h
    simpa only [Nat.zero_add, length_wordBits, stagedBank_update_query] using h
  have readValue : logLoad.Runs (AddressLog.loadCost a log) (stage (wordBits a) [])
      (stage (wordBits a) (wordBits v)) := logLoad_run pub s reg log a
  have writeReg : (loadOperand (.logPort .out) (.reg dst)).Runs (8*w+3)
      (stage (wordBits a) (wordBits v)) (post (wordBits a) (wordBits v)) := by
    have h := loadOperand_runs (src := .logPort .out) (dst := .reg dst)
      (by simp) (by simp [copySafe]) (by simp [copySafe]) (stage (wordBits a) (wordBits v)) rfl rfl
    change (loadOperand _ _).Runs ((wordBits (reg dst)).length + 7*(wordBits v).length + 3) _
      (Function.update (stagedBank pub s reg log (wordBits a) (wordBits v)) (.reg dst) (wordBits v)) at h
    rw [stagedBank_update_reg, length_wordBits, length_wordBits] at h
    exact (show w + 7*w + 3 = 8*w + 3 by omega) ▸ h
  have clearAddress : (clearPort (.logPort .query)).Runs (w+1)
      (post (wordBits a) (wordBits v)) (post [] (wordBits v)) := by
    have h := clearPort_runs (.logPort .query) (post (wordBits a) (wordBits v))
    change (clearPort _).Runs ((wordBits a).length + 1) _
      (Function.update (stagedBank pub s reg' log (wordBits a) (wordBits v)) (.logPort .query) []) at h
    simpa only [length_wordBits, stagedBank_update_query] using h
  have clearValue : (clearPort (.logPort .out)).Runs (w+1) (post [] (wordBits v)) (post [] []) := by
    have h := clearPort_runs (.logPort .out) (post [] (wordBits v))
    change (clearPort _).Runs ((wordBits v).length + 1) _
      (Function.update (stagedBank pub s reg' log [] (wordBits v)) (.logPort .out) []) at h
    simpa only [length_wordBits, stagedBank_update_out] using h
  have h := ((address.followedBy readValue).followedBy writeReg).followedBy (clearAddress.followedBy clearValue)
  rw [show (7*w+3+AddressLog.loadCost a log+(8*w+3))+(w+1+(w+1)) =
    17*w+8+AddressLog.loadCost a log by omega] at h
  simpa only [loadPrivate, stage, post, reg', a, v, stagedBank_empty] using h

/-- Uniform bound in the width and number of writes. No step loops over the
numeric value of the address. -/
theorem loadPrivate_cost_le (a : Word w) (log : WriteLog w) :
    17*w + 8 + AddressLog.loadCost a log ≤ (13*w+6)*log.length + 24*w + 15 := by
  have h := AddressLog.loadCost_le a log
  omega

end RAMTape.ISA

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapePrivateISAStore
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM

variable {w r k : ℕ}

/-- The newest write extends the private log and the instruction returns
with an empty workspace. The instruction count is independent of the old
log length and of the address stored in the register. -/
theorem storePrivate_run (addr src : Fin r) (pub : Fin k → Word w) (persistent : Word w)
    (reg : Fin r → Word w) (log : WriteLog w) :
    (storePrivate (k := k) addr src).Runs (26 * w + 11)
      (bank pub persistent reg log)
      (bank pub persistent reg ((reg addr, reg src) :: log)) := by
  let a := reg addr
  let v := reg src
  let after := (a, v) :: log
  let staged := stagedBank pub persistent reg
  have h₁ := loadOperand_runs (src := Port.reg addr) (dst := .logPort .query)
    (by simp) (by simp [copySafe]) (by simp [copySafe]) (staged log [] []) rfl rfl
  change (loadOperand _ _).Runs (0 + 7 * (wordBits a).length + 3) (staged log [] [])
    (Function.update (staged log [] []) (.logPort .query) (wordBits a)) at h₁
  simp only [staged, stagedBank_update_query, Nat.zero_add, length_wordBits] at h₁
  have h₂ := loadOperand_runs (src := Port.reg src) (dst := .logPort .out)
    (by simp) (by simp [copySafe]) (by simp [copySafe]) (staged log (wordBits a) []) rfl rfl
  change (loadOperand _ _).Runs (0 + 7 * (wordBits v).length + 3) (staged log (wordBits a) [])
    (Function.update (staged log (wordBits a) []) (.logPort .out) (wordBits v)) at h₂
  simp only [staged, stagedBank_update_out, Nat.zero_add, length_wordBits] at h₂
  have h₃ := logStore_run pub persistent reg log a v
  have h₄ := clearPort_runs (Port.logPort .query) (staged after (wordBits a) (wordBits v))
  change (clearPort _).Runs ((wordBits a).length + 1) _
    (Function.update (staged after (wordBits a) (wordBits v)) (.logPort .query) []) at h₄
  simp only [staged, stagedBank_update_query, length_wordBits] at h₄
  have h₅ := clearPort_runs (Port.logPort .out) (staged after [] (wordBits v))
  change (clearPort _).Runs ((wordBits v).length + 1) _
    (Function.update (staged after [] (wordBits v)) (.logPort .out) []) at h₅
  simp only [staged, stagedBank_update_out, length_wordBits] at h₅
  have run := h₁.followedBy (h₂.followedBy (h₃.followedBy (h₄.followedBy h₅)))
  rw [show 7 * w + 3 + (7 * w + 3 + (10 * w + 3 + (w + 1 + (w + 1)))) = 26 * w + 11 by omega] at run
  simpa only [stagedBank_empty, storePrivate] using run

end RAMTape.ISA

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamPrivateCleanup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateCleanup

open VPVNP.RAMTape VPVNP.SliceArithmetic.CallClear

variable {k : ℕ} {K L R : Type}

private theorem cleanup_exact [DecidableEq K] (ks : List K) (hd : ks.Nodup) (s : Stacks K) :
    (cleanup ks).Runs ((ks.map fun i => (s i).length).sum + ks.length + 1) s (erased ks s) := by
  induction ks generalizing s with
  | nil =>
    have h : erased [] s = s := by funext j; simp [erased]
    rw [h]
    exact Routine.runs_ret s
  | cons i ks ih =>
    obtain ⟨hi, hd⟩ := List.nodup_cons.mp hd
    have lengths : (ks.map fun j => ((Function.update s i []) j).length) =
        (ks.map fun j => (s j).length) := by
      apply List.map_congr_left
      intro j hj
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      rw [Function.update_of_ne hji]
    have bank : erased ks (Function.update s i []) = erased (i :: ks) s := by
      funext j
      by_cases hji : j = i <;> by_cases hj : j ∈ ks <;> simp [erased, hji, hj]
    have tail := ih hd (Function.update s i [])
    rw [lengths, bank] at tail
    simpa only [cleanup, List.map_cons, List.sum_cons, List.length_cons, Nat.add_assoc,
      Nat.add_left_comm, Nat.add_comm] using (clear_runs i s).followedBy tail

/-- Cleanup of a finite named bank has the same exact cost as cleanup in numerical order. -/
theorem all_runs [Fintype K] [DecidableEq K] (s : Stacks K) :
    (all K).Runs (steps s) s (fun _ => []) := by
  let e := (Fintype.equivFin K).symm
  have h := cleanup_exact (List.ofFn e) (List.nodup_ofFn.mpr e.injective) s
  have hm (i : K) : i ∈ List.ofFn e := List.mem_ofFn.mpr (e.surjective i)
  have hb : erased (List.ofFn e) s = fun _ => [] := by funext i; simp [erased, hm]
  have hs := e.sum_comp (fun i => (s i).length)
  simpa only [all, e, steps, List.map_ofFn, List.sum_ofFn, Function.comp_apply, hs,
    List.length_ofFn, hb] using h

/-- An installed cleanup resumes at the caller's designated label in exactly its local time.
Using one label map per saved sign retains that sign through every pop and the return. -/
theorem all_linked [Fintype K] [DecidableEq K] [DecidableEq L] (target : StackCode L R)
    (ports : K → L) (hp : Function.Injective ports) (label : (all K).State → R)
    (resume : R) (base : Stacks L)
    (rows : ∀ q, target (label q) = ((all K).body.code q).rename ports (fun x => x.elim resume label)) :
    StackRuns target (steps (base ∘ ports)) (label (all K).body.entry) base resume
      (installStacks ports base (fun _ => [])) := by
  have h := (all_runs (base ∘ ports)).lift ports hp (fun x => x.elim resume label) base (by
    rintro (_ | q) hr
    · contradiction
    · exact rows q)
  rwa [installStacks_eq hp base (base ∘ ports) (fun _ => rfl)] at h

end TeamPrivateCleanup

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSuccessorCap
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SuccessorCap

open TapeWord BurstRAM

private theorem update_stacks (x y t u word : List Bool) (k : ScanPort) :
    Function.update (scanStacks x y t u) k word = match k with
      | .left => scanStacks word y t u
      | .right => scanStacks x word t u
      | .tmp => scanStacks x y word u
      | .out => scanStacks x y t word := by
  funext j; cases k <;> cases j <;> simp [scanStacks]

private theorem save_run (c : Bool) (x y t u : List Bool) (hlen : x.length = y.length) :
    StackRuns code (4 * x.length + 1) (.left c) (scanStacks x y t u)
      (.restore (subScan c x y).2) (scanStacks [] [] (x.reverse ++ t) (y.reverse ++ u)) := by
  induction x generalizing c y t u with
  | nil =>
    have hy := List.length_eq_zero_iff.mp hlen.symm
    subst y
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
    exact .nil ..
  | cons x xs ih =>
    cases y with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
        List.singleton_append, subScan, scan]
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
      exact ih _ _ _ _ (Nat.succ.inj hlen)

private theorem restore_run (c : Bool) (x y t u : List Bool) (hlen : t.length = u.length) :
    StackRuns code (4 * t.length + 1) (.restore c) (scanStacks x y t u)
      (.done c) (scanStacks (t.reverse ++ x) (u.reverse ++ y) [] []) := by
  induction t generalizing x y u with
  | nil =>
    have hu := List.length_eq_zero_iff.mp hlen.symm
    subst u
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
    exact .nil ..
  | cons a t ih =>
    cases u with
    | nil => simp at hlen
    | cons b u =>
      simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
      exact ih _ _ _ (Nat.succ.inj hlen)

/-- Exactly eight stack instructions per bit and two empty pops. The final
state holds the unsigned comparison and all four stacks have their entry values. -/
theorem run (x y : List Bool) (hlen : x.length = y.length) :
    StackRuns code (8 * x.length + 2) (.left true) (scanStacks x y [] [])
      (.done (decide (value x ≤ value y))) (scanStacks x y [] []) := by
  have hb : (subScan true x y).2 = decide (value x ≤ value y) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [Bool.toNat_true, Nat.lt_succ_iff, decide_eq_true_eq] using
      subScan_borrow (c := true) hlen
  have hf := save_run true x y [] [] hlen
  have hr := restore_run (subScan true x y).2 [] [] x.reverse y.reverse (by simpa)
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse, hb] at hf hr
  convert hf.trans hr using 1
  omega

/-- A caller can use any four distinct ports. The entire caller stack bank
is restored, and the caller can use the terminal flag to select its continuation. -/
theorem run_lift {K Q : Type*} [DecidableEq K] {target : StackCode K Q}
    (ports : ScanPort → K) (hp : Function.Injective ports) (labels : State → Q)
    (rows : ∀ q, (code q).returns = false → target (labels q) = (code q).rename ports labels)
    (s : Stacks K) (hlen : (s (ports .left)).length = (s (ports .right)).length)
    (ht : s (ports .tmp) = []) (hu : s (ports .out) = []) :
    StackRuns target (8 * (s (ports .left)).length + 2) (labels (.left true)) s
      (labels (.done (decide (value (s (ports .left)) ≤ value (s (ports .right)))))) s := by
  have he := installStacks_eq hp s (scanStacks (s (ports .left)) (s (ports .right)) [] [])
    (by intro k; cases k <;> first | rfl | exact ht | exact hu)
  simpa only [he] using (run _ _ hlen).lift ports hp labels s rows

end RAMTape.SuccessorCap

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamBurstProbeStepWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstProbeStep

open VPVNP BurstRAM RAMTape

variable {K : Type} [DecidableEq K] {w : ℕ}

private theorem scan_runs (carry : Bool) (xs tmp : List Bool) :
    StackRuns scan.standalone (2*xs.length+1) (some (.inl carry)) (bank xs tmp) none
      (bank [] ((UnaryWord.incScan carry xs).1.reverse ++ tmp)) := by
  have update (a b v : List Bool) (i : Bool) : Function.update (bank a b) i v =
      (if i then bank a v else bank v b) := by funext j; cases i <;> cases j <;> rfl
  induction xs generalizing carry tmp with
  | nil =>
    refine .cons (.pop rfl) ?_
    simp only [bank, update, List.head?_nil, List.tail_nil, Option.map_none,
      Bool.false_eq_true, ↓reduceIte, UnaryWord.incScan, List.reverse_nil, List.nil_append]
    exact .nil ..
  | cons b xs ih =>
    rw [List.length_cons, Nat.mul_succ]
    refine .cons (.pop rfl) (.cons (.push rfl) ?_)
    simpa only [bank, update, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.head?_cons,
      Option.map_some, UnaryWord.incScan, List.reverse_cons, List.append_assoc, List.singleton_append]
      using ih (b && carry) ((b ^^ carry)::tmp)

private theorem small_runs (xs : List Bool) :
    small.Runs (4*xs.length+2) (bank xs []) (bank (UnaryWord.incScan true xs).1 []) := by
  let y := (UnaryWord.incScan true xs).1
  have first : (FiniteRoutine.ofRoutine scan).Runs (2*xs.length+1) (bank xs []) (bank [] y.reverse) := by
    change StackRuns scan.standalone _ (some (.inl true)) _ none _
    simpa only [List.append_nil] using scan_runs true xs []
  have last := EvaluatorRadixDivision.reverseOnto_runs (src := true) (dst := false) (by decide)
    (bank [] y.reverse) (bank y []) rfl (by simp [bank]) (fun k h h' => by cases k <;> contradiction)
  have hl : y.length = xs.length := UnaryWord.incScan_length ..
  simpa only [small, bank, List.length_reverse, hl,
    show 2*xs.length+1+(2*xs.length+1) = 4*xs.length+2 by omega] using first.followedBy last

/-- The fixed-width increment uses four stack operations per bit, independent of overflow. -/
theorem increment_runs (word tmp : K) (hne : word ≠ tmp) (s : Stacks K) (a : Word w)
    (hx : s word = wordBits a) (ht : s tmp = []) :
    (increment word tmp).Runs (4*w+2) s (Function.update s word (wordBits (next a))) := by
  let y := (UnaryWord.incScan true (wordBits a)).1
  have hl : y.length = w := (UnaryWord.incScan_length ..).trans (length_wordBits _)
  have hv : TapeWord.value y < 2^w := hl ▸ TapeWord.value_lt y
  have hy : y = wordBits (next a) := by
    apply TapeWord.eq_of_length_value (hl.trans (length_wordBits _).symm)
    rw [← Nat.mod_eq_of_lt hv, TapeWord.value_wordBits, next, Fin.val_ofNat]
    have h := congrArg (· % (2^w)) (UnaryWord.incScan_value true (wordBits a))
    simpa only [length_wordBits, Nat.add_mul_mod_self_left, TapeWord.value_wordBits, Bool.toNat_true] using h
  have hr := small_runs (wordBits a)
  rw [length_wordBits, show (UnaryWord.incScan true (wordBits a)).1 = wordBits (next a) from hy] at hr
  have inj : Function.Injective (counters word tmp) := by
    intro i j he; cases i <;> cases j <;> simp_all [counters]
  apply small.runs_onPorts_framed inj hr
  · intro i; cases i <;> assumption
  · intro i; cases i <;> simp [counters, bank, hne.symm, ht]
  · intro k hk; exact Function.update_of_ne (Ne.symm (hk false)) ..

end TeamBurstProbeStep

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.AffinePinIndex
section

namespace OAI
namespace Computability
namespace VPVNP

namespace AffinePin.Index

open RAMTape EvaluatorRadixDivision

theorem decode_runs (xs : List Bool) : ∃ k ≤ 7*TapeWord.value xs + 6*xs.length+2,
    decode.Runs k (bank xs [] 0) (bank [] [] (TapeWord.value xs)) := by
  have rev := reverseOnto_runs (src := Port.bits) (dst := .high) (by decide)
    (bank xs [] 0) (bank [] xs.reverse 0) rfl (by simp [bank])
    (by intro j h h'; cases j <;> first | rfl | exact (h rfl).elim | exact (h' rfl).elim)
  obtain ⟨k,hk,hr⟩ := SortRowAddress.Unary.runs xs
  have dec : (SortRowAddress.Unary.routine.onPorts unaryPorts).Runs k (bank [] xs.reverse 0)
      (bank [] [] (TapeWord.value xs)) := by
    apply FiniteRoutine.runs_onPorts_framed _ (by decide) hr
    · intro j; cases j <;> rfl
    · intro j; cases j <;> rfl
    · intro j hj; cases j <;> first | rfl | exact (hj .bits rfl).elim | exact (hj .out rfl).elim
  refine ⟨_, ?_, rev.followedBy dec⟩
  change 2*xs.length+1+k ≤ _
  omega

end AffinePin.Index

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamBurstProbeEntry
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstEntry

open VPVNP BurstRAM RAMTape

private theorem check_runs {w : ℕ} {a q c : Word w} {s : Stacks Port} (h : Ready a q c s) :
    check.Runs (18*w+8) s (marked s (decide (q.val ≤ c.val ∧ a.val+q.val ≤ 2^w))) := by
  refine TeamBurstGuard.program.runs_onPorts_framed (ports := Port.guard) (fun _ _ he => Port.guard.inj he) (TeamBurstGuard.runs a q c _
    h.operands) (fun _ => rfl) ?_ ?_
  · intro k
    by_cases hk : k = .flag <;> simp [marked, flag, hk]
  · intro k hk
    exact Function.update_of_ne (Ne.symm (hk .flag)) ..

private theorem load_runs {w : ℕ} {a q c : Word w} {s : Stacks Port} (h : Ready a q c s) :
    ∃ t ≤ 7*q.val+11*w+4, load.Runs t s (prepared s q.val) := by
  let mid := Function.update s (.guard .lengthCopy) (wordBits q)
  have hq : s (.guard .length) = wordBits q := h.operands.length
  have hcopy : s (.guard .lengthCopy) = [] := h.operands.lengthCopy
  have ht : s (.guard .temp) = [] := h.operands.temp
  have copy := SuccessorFields.prependCopy_runs (.guard .length) (.guard .lengthCopy) (.guard .temp)
    (by decide) (by decide) (by decide) s ht
  rw [hq, length_wordBits, hcopy, List.append_nil] at copy
  obtain ⟨k,hk,run⟩ := AffinePin.Index.decode_runs (wordBits q)
  rw [length_wordBits, TapeWord.value_wordBits] at hk
  rw [TapeWord.value_wordBits] at run
  have decode : (AffinePin.Index.decode.onPorts decodePorts).Runs k mid (prepared s q.val) := by
    apply FiniteRoutine.runs_onPorts_framed _ (by decide) run
    · intro i
      cases i <;> simp [mid, decodePorts, AffinePin.Index.bank, h.marks, h.high, ht]
    · intro i
      cases i <;> simp [prepared, decodePorts, AffinePin.Index.bank, hcopy, h.high, ht]
    · intro i hi
      exact (Function.update_of_ne (Ne.symm (hi .index)) ..).trans
        (Function.update_of_ne (Ne.symm (hi .bits)) ..).symm
  exact ⟨_, by omega, copy.followedBy decode⟩

private theorem pop_marked (s : Stacks Port) (b : Bool) :
    Function.update (marked s b) flag (s flag) = s := by
  simp [marked, Function.update_idem, Function.update_eq_self]

/-- A valid interval passes its bounds check and decodes its length in linear time
in the width and the number of requested words. -/
theorem runs {w : ℕ} {a q c : Word w} {s : Stacks Port} (h : Ready a q c s)
    (legal : q.val ≤ c.val ∧ a.val + q.val ≤ 2^w) :
    ∃ t ≤ 7*q.val+29*w+13, program.Runs t s (prepared s q.val) := by
  obtain ⟨k,hk,run⟩ := load_runs h
  have guard := check_runs h
  rw [decide_eq_true legal] at guard
  have branch := Routine.runs_popCase_true flag (.halt false) (.halt false) load.body
    (s := marked s true) (tail := s flag) (Function.update_self ..)
    (pop_marked s true ▸ run)
  rw [pop_marked] at branch
  exact ⟨_, by omega, guard.followedBy (b := .ofRoutine (Routine.popCase flag (.halt false) (.halt false) load.body)) branch⟩

/-- The rejection occurs inside the routine and survives linking its normal return
to an arbitrary continuation. -/
theorem rejection_code : program.body.code rejection = .halt false := rfl

/-- For an over-cap or out-of-range interval, the guard reaches the rejecting label
after exactly the comparison and one flag pop. No unary expansion is performed. -/
theorem invalid_runs {w : ℕ} {a q c : Word w} {s : Stacks Port} (h : Ready a q c s)
    (bad : ¬ (q.val ≤ c.val ∧ a.val + q.val ≤ 2^w)) :
    StackRuns program.body.standalone (18*w+9) (some program.body.entry) s (some rejection) s := by
  have guard := check_runs h
  rw [decide_eq_false bad] at guard
  let branch := Routine.popCase flag (.halt false) (.halt false) load.body
  have lead := guard.link program.body Sum.inl (some (.inr branch.entry)) (fun _ => rfl)
  let dest : Option Bool → Option program.State
    | none => some (.inr (.inr (.inl ())))
    | some false => some rejection
    | some true => some (.inr (.inr (.inr (.inr load.body.entry))))
  have row : program.body.standalone (some (.inr branch.entry)) = .pop flag dest := by
    change StackOp.pop flag _ = StackOp.pop flag dest
    congr 1
    funext b
    rcases b with _ | (_ | _) <;> rfl
  have step : StackStep program.body.standalone (some (.inr branch.entry)) (marked s false)
      (some rejection) s := by
    simpa only [marked, Function.update_self, List.head?_cons, List.tail_cons, Function.update_idem,
      Function.update_eq_self, dest] using (StackStep.pop (s := marked s false) row)
  exact lead.trans (.cons step (.nil ..))

end TeamBurstEntry

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeRecordBuffer
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.RecordBuffer

open BurstRAM RAMMemory RAMSerialization

variable {w H : ℕ}

/-- Constructing a single probe or initialization record does not change
the caller's five word registers. It extends the physical array once. -/
theorem Holds.emit {hw : 2 ≤ w} {records : List (WordRecord w)} {s : Stacks Port}
    (h : Holds hw H records s) (hfree : records.length < 4*H) (r : WordRecord w)
    (hf : ∀ j, s (.field j) = BurstRAM.wordBits ((recordFormat hw).words (some r) j)) :
    let left := List.replicate (4*H-(records.length+1)) true
    let t := emitted s left (List.ofFn ((recordFormat hw).encode (some r)))
    appendRecord.Runs (25*w+12) s t ∧ Holds hw H (records++[r]) t := by
  dsimp only
  have hlen : 4*H-records.length = 4*H-(records.length+1)+1 := by omega
  refine ⟨appendRecord_run hw (some r) s _ (by rw [h.remaining, hlen, List.replicate_succ]) h.scratch hf,
    ⟨by simp; omega, by simpa [emitted] using h.scratch, by simpa [emitted] using h.zeros, ?_, ?_,
      by simpa [emitted] using h.output⟩⟩
  · simp [emitted]
  · simp [emitted, h.buffer, serialized, List.reverse_append]

end RAMTape.RecordBuffer

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeInputEmitWord
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputEmit

open VPVNP BurstRAM RAMTape TapeWord

private theorem ports_inj (m : Move) : Function.Injective (ports m) := by
  intro i j h
  cases m <;> cases i <;> cases j <;> simp_all [ports, Move.src, Move.dst]

private theorem scan_runs {A : Type} [Fintype A] (m : Move) (step : A → Bool → Bool × A)
    (a final : A) (s : Stacks Port) (z : List Bool) {t : ℕ}
    (ht : s (.buffer .temp) = []) (ho : s (.buffer .output) = [])
    (h : StackRuns (Operand.code step) t (.clear a) (scanStacks (s m.src) [] [] (s m.dst))
      (.done final) (scanStacks (s m.src) [] [] z)) :
    (scan m step a).Runs t s (Function.update s m.dst z) := by
  apply FiniteRoutine.runs_ofStackCode_framed (ports_inj m) (normal := normal) rfl
    (exit := .done final) rfl (fun q hn => by cases q <;> first | rfl | contradiction) h
  · intro i; cases i <;> first | rfl | exact ht | exact ho
  · intro i
    cases m <;> cases i <;> simp [ports, Move.dst, Move.src, scanStacks, ht, ho]
  · intro k hk; exact Function.update_of_ne (Ne.symm (hk .out)) ..

private theorem delay_spec (p : Bool) (xs : List Bool) :
    (Operand.emitted delay p xs).1.length = xs.length ∧
    value (Operand.emitted delay p xs).1 + 2^xs.length * (Operand.emitted delay p xs).2.toNat =
      p.toNat + 2*value xs := by
  induction xs generalizing p with
  | nil => simp [Operand.emitted, value]
  | cons b xs ih =>
    obtain ⟨hl, hv⟩ := ih b
    simp only [Operand.emitted, delay, List.length_cons, hl, value, pow_succ]
    constructor
    · trivial
    · rw [show 2^xs.length*2*(Operand.emitted delay b xs).2.toNat =
          2*(2^xs.length*(Operand.emitted delay b xs).2.toNat) by ring]
      omega

private theorem inc_emitted (p : Bool) (xs : List Bool) :
    Operand.emitted inc p xs = UnaryWord.incScan p xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons b xs ih => simp [Operand.emitted, UnaryWord.incScan, inc, ih]

/-- The word scanner performs one pass in each direction and clears the old destination. -/
theorem load_runs {w : ℕ} (m : Move) (op : Op) (s : Stacks Port) (a : Word w)
    (hs : s m.src = wordBits a) (ht : s (.buffer .temp) = []) (ho : s (.buffer .output) = []) :
    (load m op).Runs ((s m.dst).length + 7*w+3) s
      (Function.update s m.dst (wordBits (Fin.ofNat (2^w) (op.eval a.val)))) := by
  let xs := wordBits a
  have len : xs.length = w := length_wordBits _
  cases op with
  | copy =>
    have ha : Fin.ofNat (2^w) a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
    rw [Op.eval, ha]
    apply scan_runs m _ _ () _ _ ht ho
    simpa only [hs, length_wordBits] using Operand.copy_run (wordBits a) (s m.dst)
  | literal n =>
    obtain ⟨z, hr⟩ := Operand.literal_run n a (s m.dst)
    apply scan_runs m _ _ z _ _ ht ho
    simpa only [hs, Op.eval] using hr
  | double p =>
    obtain ⟨hl, hv⟩ := delay_spec p xs
    let z := Operand.emitted delay p xs
    have hlo := value_lt z.1
    rw [show z.1.length = w from hl.trans len] at hlo
    have he : z.1 = wordBits (Fin.ofNat (2^w) (2*a.val+p.toNat)) := by
      apply eq_of_length_value (by simp only [length_wordBits]; exact hl.trans len)
      rw [value_wordBits, Fin.val_ofNat, Nat.add_comm]
      rw [← Nat.mod_eq_of_lt hlo]
      have hmod := congrArg (· % (2^w)) hv
      simpa only [len, Nat.add_mul_mod_self_left, xs, value_wordBits] using hmod
    apply scan_runs m _ _ z.2 _ _ ht ho
    simpa only [hs, xs, length_wordBits, Op.eval, ← he] using Operand.run delay p xs (s m.dst)
  | increment =>
    let z := UnaryWord.incScan true xs
    have hl : z.1.length = w := (UnaryWord.incScan_length ..).trans len
    have hlo := value_lt z.1
    rw [hl] at hlo
    have he : z.1 = wordBits (Fin.ofNat (2^w) (a.val+1)) := by
      apply eq_of_length_value (by simp only [length_wordBits]; exact hl)
      rw [← Nat.mod_eq_of_lt hlo]
      have hmod := congrArg (· % (2^w)) (UnaryWord.incScan_value true xs)
      simpa only [len, Nat.add_mul_mod_self_left, xs, value_wordBits,
        Bool.toNat_true, Fin.val_ofNat] using hmod
    apply scan_runs m _ _ z.2 _ _ ht ho
    simpa only [hs, inc_emitted, xs, length_wordBits, Op.eval, ← he] using Operand.run inc true xs (s m.dst)

end TeamTapeInputEmit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamProbeStage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamProbeEmit

open VPVNP BurstRAM RAMTape RAMSerialization

private theorem ports_inj (k : Operand) : Function.Injective (ports k) := by
  intro a b he
  cases a <;> cases b <;> simp_all [ports]

variable {W H : ℕ} {hw : 2 ≤ W} {z : Operand → Word W}
variable {rs : List (WordRecord W)} {s : Stacks Port} {phase : Bool}

private theorem field_value (ha : 2*(z .address).val+phase.toNat < 2^W) (j : Fin 5) :
    Fin.ofNat (2^W) ((operation phase j).eval (z (source phase j)).val) =
      (recordFormat hw).words (some (half z phase)) j := by
  have small : 4 ≤ 2^W := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  have hz (k : Operand) : (z k).val < 2^W := (z k).isLt
  have haddr : (z .address).val < 2^W := by omega
  fin_cases j <;> cases phase <;> apply Fin.ext <;>
    first | rfl | (change (_ % (2^W)) = _; simp [operation, source, TeamTapeInputEmit.Op.eval,
      half, recordFormat, Nat.mod_eq_of_lt (show 2 < 2^W by omega),
      Nat.mod_eq_of_lt (show 3 < 2^W by omega)]; first | rfl | exact Nat.mod_eq_of_lt haddr | exact Nat.mod_eq_of_lt (hz _))

private theorem load_runs (ready : Ready hw H z rs s) (ha : 2*(z .address).val+phase.toNat < 2^W)
    (j : Fin 5) :
    (load phase j).Runs ((s (.buffer (.field j))).length+7*W+3) s
      (Function.update s (.buffer (.field j)) (BurstRAM.wordBits ((recordFormat hw).words (some (half z phase)) j))) := by
  let p := ports (source phase j)
  have h := TeamTapeInputEmit.load_runs (.stage j) (operation phase j) (s ∘ p)
    (z (source phase j)) (ready.lifted _) ready.buffer.scratch ready.buffer.output
  simp only [TeamTapeInputEmit.Move.dst] at h
  rw [field_value (hw := hw) ha j] at h
  apply FiniteRoutine.runs_onPorts_framed _ (ports_inj _) h (fun _ => rfl)
  · intro k
    cases k with
    | bits | cursor => simp [ports, p]
    | buffer i =>
      by_cases hi : i = .field j <;> simp [ports, p, hi]
  · intro k hk
    exact Function.update_of_ne (Ne.symm (hk (.buffer (.field j)))) ..

private theorem updateField (ready : Ready hw H z rs s) (j : Fin 5) (v : Word W) :
    Ready hw H z rs (Function.update s (.buffer (.field j)) (BurstRAM.wordBits v)) := by
  refine ⟨fun k => by simpa using ready.lifted k, ?_, ?_⟩
  · obtain ⟨h1,h2,h3,h4,h5,h6⟩ := ready.buffer
    exact ⟨h1, by simpa using h2, by simpa using h3, by simpa using h4,
      by simpa using h5, by simpa using h6⟩
  · intro i
    by_cases hij : i = j
    · subst i; simp
    · simpa [hij] using ready.fields i

private theorem stage_runs (ready : Ready hw H z rs s) (ha : 2*(z .address).val+phase.toNat < 2^W)
    (js : List (Fin 5)) :
    ∃ t out, t ≤ js.length*(8*W+3)+1 ∧ (stage phase js).Runs t s out ∧
      Ready hw H z rs out ∧ (∀ k, out (.operand k) = s (.operand k)) ∧ out .temp = s .temp ∧
      ∀ j, out (.buffer (.field j)) =
        if j ∈ js then BurstRAM.wordBits ((recordFormat hw).words (some (half z phase)) j)
        else s (.buffer (.field j)) := by
  induction js generalizing s with
  | nil => exact ⟨1,s,by simp,Routine.runs_ret s,ready,fun _ => rfl,rfl,by simp⟩
  | cons j js ih =>
    let v := (recordFormat hw).words (some (half z phase)) j
    let mid := Function.update s (.buffer (.field j)) (BurstRAM.wordBits v)
    obtain ⟨t,out,ht,hr,hs,hk,htmp,hf⟩ := ih (s := mid) (updateField ready j v)
    refine ⟨_,out,?_,(load_runs ready ha j).followedBy hr, hs,
      fun k => by simpa [mid] using hk k, by simpa [mid] using htmp, ?_⟩
    · rw [List.length_cons, Nat.succ_mul js.length (8*W+3)]; have := ready.fields j; omega
    · intro i
      rw [hf]
      by_cases hi : i ∈ js <;> by_cases hj : i = j <;> simp_all [mid, v]

/-- Emitting a physical probe half uses one free slot and preserves the input operands
and scratch port. The tick and phase ordinal are the ones used by the physical sorter. -/
theorem emitHalf_runs (ready : Ready hw H z rs s) (ha : 2*(z .address).val+phase.toNat < 2^W)
    (free : rs.length < 4*H) :
    ∃ t out, t ≤ 65*W+28 ∧ (emitHalf phase).Runs t s out ∧
      Ready hw H z (rs ++ [half z phase]) out ∧
      (∀ k, out (.operand k) = s (.operand k)) ∧ out .temp = s .temp := by
  obtain ⟨t,mid,ht,hr,hm,hk,htmp,hfields⟩ := stage_runs ready ha (List.finRange 5)
  let r := half z phase
  have hf (j : Fin 5) : mid (.buffer (.field j)) = BurstRAM.wordBits ((recordFormat hw).words (some r) j) :=
    by simpa only [List.mem_finRange, ite_true] using hfields j
  obtain ⟨em, holds⟩ := hm.buffer.emit free r hf
  let small := RecordBuffer.emitted (mid ∘ Port.buffer) (List.replicate (4*H-(rs.length+1)) true)
    (List.ofFn ((recordFormat hw).encode (some r)))
  let out := installStacks Port.buffer mid small
  have hu (k : RecordBuffer.Port) : out (.buffer k) = small k :=
    installStacks_at (fun _ _ he => Port.buffer.inj he) ..
  have ho {k : Port} (hk' : ∀ p, Port.buffer p ≠ k) : out k = mid k := installStacks_outside _ _ hk'
  have he : (RecordBuffer.appendRecord.onPorts Port.buffer).Runs (25*W+12) mid out :=
    RecordBuffer.appendRecord.runs_onPorts_framed (fun _ _ hh => Port.buffer.inj hh) em
      (fun _ => rfl) hu (fun _ h => ho h)
  refine ⟨_,out,?_,hr.followedBy he,?_,fun k => (ho (by simp)).trans (hk k), (ho (by simp)).trans htmp⟩
  · rw [List.length_finRange] at ht; omega
  · refine ⟨fun k => (ho (by simp)).trans (hm.lifted k), ?_, ?_⟩
    · have eq : out ∘ Port.buffer = small := funext hu
      rw [eq]; exact holds
    · intro j
      rw [hu]
      simpa [small, RecordBuffer.emitted] using hm.fields j

end TeamProbeEmit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamGuessWord
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamGuessWord

open VPVNP.RAMTape TeamStack

private theorem update_bank (w s out bits : List Bool) (p : Port) :
    Function.update (bank w s out) p bits = match p with
      | .width => bank bits s out | .saved => bank w bits out | .out => bank w s bits := by
  funext i; cases p <;> cases i <;> rfl

/-- Restore the width template after guessing. -/
theorem restore_run (w saved out : List Bool) :
    StackRuns code (2*saved.length+1) .restore (bank w saved out) .done (bank (saved.reverse++w) [] out) := by
  induction saved generalizing w with
  | nil =>
    refine .cons (.pop rfl) ?_
    simp only [update_bank, bank, List.head?_nil, List.tail_nil, Option.elim_none, List.reverse_nil, List.nil_append, List.length_nil, Nat.mul_zero]
    exact .nil ..
  | cons b bs ih =>
    rw [List.length_cons, show 2*(bs.length+1)+1 = ((2*bs.length+1)+1)+1 by omega]
    refine .cons (.pop rfl) (.cons (.push rfl) ?_)
    simp only [update_bank, bank, List.tail_cons,
      List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (b :: w)

variable {K Q : Type*} [DecidableEq K]

end TeamGuessWord

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamPrivateTape
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateTape

open VPVNP.RAMTape

variable {Q : Type*} {d : ℕ}

private theorem heads_update (cmd : Command Q d) (t : Fin d → Track) (i : Fin d) :
    heads (updateLane cmd t i) = Function.update (heads t) i ((cmd.apply t i).head) := by
  funext j
  by_cases h : j = i <;> simp [h, updateLane, heads]

private theorem bank_stay (cmd : Command Q d) (t : Fin d → Track) (i : Fin d)
    (h : cmd.direction i = none) : bank (updateLane cmd t i) = bank t := by
  funext j
  obtain ⟨j, side⟩ := j
  by_cases hj : j = i <;> cases side <;> simp [bank, updateLane, hj, Command.apply, h, Track.move]

private theorem bank_move (cmd : Command Q d) (t : Fin d → Track) (i : Fin d) (side : Bool)
    (h : cmd.direction i = some side) :
    Function.update (Function.update (bank t) (i, !side) (cmd.write i :: bank t (i, !side)))
      (i, side) ((bank t (i, side)).tail) = bank (updateLane cmd t i) := by
  funext j
  obtain ⟨j, k⟩ := j
  by_cases hj : j = i <;> cases side <;> cases k <;>
    simp [Function.update, bank, updateLane, hj, Command.apply, h, Track.move]

private theorem sweep_lane (P : Table Q d) (cmd : Command Q d) (t : Fin d → Track) (i : Fin d) :
    StackRuns (code P) 2 (.sweep cmd i.castSucc (heads t)) (bank t)
      (.sweep cmd i.succ (heads (updateLane cmd t i))) (bank (updateLane cmd t i)) := by
  cases h : cmd.direction i with
  | none =>
    have step : code P (.sweep cmd i.castSucc (heads t)) = .goto (.stay cmd i (heads t)) := by
      simp [code, i.isLt, h]
    rw [bank_stay cmd t i h, heads_update]
    simp only [Command.apply, h, Track.move]
    exact .cons (.goto step) (.cons (.goto rfl) (.nil ..))
  | some side =>
    have step : code P (.sweep cmd i.castSucc (heads t)) =
        .push (i, !side) (cmd.write i) (.popSide cmd i side (heads t)) := by simp [code, i.isLt, h]
    have hdiff : (i, side) ≠ (i, !side) := by cases side <;> simp
    rw [heads_update, ← bank_move cmd t i side h]
    have hhead : (cmd.apply t i).head = (bank t (i, side)).head?.getD false := by
      cases side <;> simp [Command.apply, h, Track.move, bank]
    rw [hhead]
    refine .cons (.push step) (.cons (.pop rfl) ?_)
    rw [Function.update_of_ne hdiff]
    exact .nil ..

private theorem partial_succ (cmd : Command Q d) (t : Fin d → Track) (i : Fin d) :
    partialTape cmd t (i.val + 1) = updateLane cmd (partialTape cmd t i.val) i := by
  funext j
  by_cases he : j = i
  · subst j
    simp [updateLane, partialTape, Command.apply]
  · have hn : j.val ≠ i.val := fun e => he (Fin.ext e)
    have hlt : j.val < i.val + 1 ↔ j.val < i.val := by omega
    simp [partialTape, updateLane, he, hlt]

private theorem sweep_suffix (P : Table Q d) (cmd : Command Q d) (t : Fin d → Track)
    (remaining : ℕ) (i : Fin (d+1)) (h : i.val + remaining = d) :
    StackRuns (code P) (2 * remaining + 1) (.sweep cmd i (heads (partialTape cmd t i.val)))
      (bank (partialTape cmd t i.val)) (.ready cmd.next (heads (cmd.apply t))) (bank (cmd.apply t)) := by
  induction remaining generalizing i with
  | zero =>
    have hi : i.val = d := by omega
    have he : partialTape cmd t i.val = cmd.apply t := by
      funext j; simp [partialTape, hi, j.isLt]
    rw [he]
    exact .cons (.goto (by simp [code, hi])) (.nil ..)
  | succ n ih =>
    let j : Fin d := ⟨i, by omega⟩
    have he : i = j.castSucc := Fin.ext rfl
    have run := (sweep_lane P cmd (partialTape cmd t i.val) j).trans
      (show StackRuns (code P) (2*n+1)
        (.sweep cmd j.succ (heads (updateLane cmd (partialTape cmd t i.val) j)))
        (bank (updateLane cmd (partialTape cmd t i.val) j))
        (.ready cmd.next (heads (cmd.apply t))) (bank (cmd.apply t)) by
          rw [← partial_succ cmd t j]
          exact ih j.succ (by dsimp [j]; omega))
    rw [show 2 * (n+1) + 1 = 2 + (2*n+1) by omega, he]
    exact run

/-- The entire deterministic sweep between native steps. It includes a final jump to
the ready state and has an exact linear-in-tracks cost. -/
theorem sweep_run (P : Table Q d) (cmd : Command Q d) (t : Fin d → Track) :
    StackRuns (code P) (2 * d + 1) (.sweep cmd 0 (heads t)) (bank t)
      (.ready cmd.next (heads (cmd.apply t))) (bank (cmd.apply t)) := by
  have hz : partialTape cmd t 0 = t := by funext j; simp [partialTape]
  simpa only [Fin.val_zero, hz] using sweep_suffix P cmd t d 0 (by simp)

end TeamPrivateTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamPrivateRepresentation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateTape

variable {Q Γ : Type*} {m g d : ℕ}

/-- The total length of all private bit stacks is exactly the occupied-cell count. -/
theorem bank_cells (t : Fin d → Track) : (∑ i : Port d, (bank t i).length) = cells t := by
  rw [Fintype.sum_prod_type]
  simp [cells, bank, Nat.add_comm]

/-- One native transition adds at most one occupied cell on each track. -/
theorem cells_apply_le (c : Command Q d) (t : Fin d → Track) : cells (c.apply t) ≤ cells t + d := by
  calc
    _ ≤ ∑ j, (((t j).left.length + (t j).right.length) + 1) := by
      apply Finset.sum_le_sum
      intro j _
      cases h : c.direction j with
      | none => simp [Command.apply, h, Track.move]
      | some dir =>
        cases dir <;> simp [Command.apply, h, Track.move] <;> omega
    _ = _ := by simp [cells, Finset.sum_add_distrib]

/-- The binary input occupies at most its length times the fixed symbol width. -/
theorem input_cells_le (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (bs : List Bool) :
    cells (tracks a (input a.blank digit i bs)) ≤ bs.length * g := by
  unfold cells tracks
  rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun z : Fin m × Fin g =>
    ((input a.blank digit i bs z.1).track a z.2).left.length +
      ((input a.blank digit i bs z.1).track a z.2).right.length) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ j : Fin m, ∑ _ : Fin g, if j = i then bs.length else 0 := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro k _
      by_cases he : j = i <;> simp [input, SymbolTape.track, he]
    _ = _ := by simp [Nat.mul_comm]

end TeamPrivateTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamPrivateFragment
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateFragment

open VPVNP.RAMTape TeamPrivateTape

variable {K R : Type} {Q : Type*} {d : ℕ}

/-- Space along a native path grows by at most one cell per track per transition. -/
theorem Run.cells_le {P : Table Q d} {n q t bs out u} (run : Run P n q t bs out u) :
    cells u ≤ cells t + n * d := by
  induction run with
  | stop => simp
  | @one q t c n bs out u _ _ ih =>
    have := cells_apply_le c t
    exact ih.trans (by rw [Nat.succ_mul]; omega)
  | @two q t l r n bs out u b _ _ ih =>
    have := cells_apply_le (if b then r else l) t
    exact ih.trans (by rw [Nat.succ_mul]; omega)

/-- Lifting a deterministic stack segment to replay leaves all choice bits untouched. -/
theorem replay_segment [DecidableEq K] {C : StackCode K R} {n q s q' s'}
    (run : StackRuns C n q s q' s') (bs : List Bool) :
    StackRuns (replay C) n (q, bs) s (q', bs) s' := by
  induction run with
  | nil => exact .nil ..
  | cons step _ ih =>
    cases step with
    | push h => exact .cons (.push (by simp [replay, h])) ih
    | @pop k f h => exact .cons (.pop (k := k) (f := fun b => (f b, bs)) (by simp [replay, h, Function.comp_def])) ih
    | goto h => exact .cons (.goto (by simp [replay, h])) ih

private theorem install_twice (ports : Port d → K) (hp : Function.Injective ports)
    (base : Stacks K) (s u : Stacks (Port d)) :
    installStacks ports (installStacks ports base s) u = installStacks ports base u := by
  funext k
  by_cases hk : ∃ j, ports j = k
  · obtain ⟨j, rfl⟩ := hk; simp [installStacks_at hp]
  · simp [installStacks_outside (hl := not_exists.mp hk)]

private theorem linked_sweep [DecidableEq K] (P : Table Q d) (ports : Port d → K)
    (hp : Function.Injective ports) (label : Label Q d → R) (resume : Option Bool → R)
    (C : StackCode K R) (hr : ∀ z, C (label z) = rows P ports label resume z)
    (base : Stacks K) (c : Command Q d) (t : Fin d → Track) (bits : List Bool) :
    StackRuns (replay C) (2*d+1) (label (.inl (.sweep c 0 (heads t))), bits)
      (installStacks ports base (bank t)) (entry label c.next (c.apply t), bits)
      (installStacks ports base (bank (c.apply t))) := by
  apply replay_segment
  apply (sweep_run P c t).lift ports hp (label ∘ Sum.inl) base
  intro u hu
  rw [Function.comp_apply, hr]
  cases h : code P u <;> simp_all [rows]

/-- Replay of an actual native path enters the specified sign continuation with its exact
choices consumed, all private bit stacks empty, and every caller stack outside the bank
preserved. The exact cost includes clearing all occupied cells and checking each empty port. -/
theorem run_linked [DecidableEq K] {P : Table Q d} {n q t bs out u} (native : Run P n q t bs out u)
    (ports : Port d → K) (hp : Function.Injective ports) (label : Label Q d → R)
    (resume : Option Bool → R) (C : StackCode K R) (hr : ∀ z, C (label z) = rows P ports label resume z)
    (base : Stacks K) (suffix : List Bool) :
    StackRuns (replay C) (n * (2*d+2) + 1 + TeamPrivateCleanup.steps (bank u))
      (entry label q t, bs ++ suffix) (installStacks ports base (bank t))
      (resume out, suffix) (installStacks ports base (fun _ => [])) := by
  induction native with
  | @stop q t accept neg h =>
    let out := if accept then some neg else none
    have hc := TeamPrivateCleanup.all_linked C ports hp (fun z => label (.inr (out,z))) (resume out)
      (installStacks ports base (bank t)) (fun z => hr (.inr (out,z)))
    have hb : installStacks ports base (bank t) ∘ ports = bank t := funext (fun j => installStacks_at hp base (bank t) j)
    rw [hb, install_twice ports hp] at hc
    have he : C (entry label q t) =
        .goto (label (.inr (out, (TeamPrivateCleanup.all (Port d)).body.entry))) := by
      rw [entry, hr]; simp [rows, code, h, negative, out]
    simpa only [Nat.zero_mul, Nat.zero_add, Nat.add_comm 1, List.nil_append] using
      (StackRuns.cons (StackStep.goto (by simp [replay, he])) (replay_segment hc suffix))
  | @one q t c n bs out u h _ ih =>
    have he : C (entry label q t) = .goto (label (.inl (.sweep c 0 (heads t)))) := by
      rw [entry, hr]; simp [rows, code, h]
    have sweep := linked_sweep P ports hp label resume C hr base c t (bs ++ suffix)
    rw [show (n+1)*(2*d+2) + 1 + TeamPrivateCleanup.steps (bank u) =
      ((2*d+1) + (n*(2*d+2)+1+TeamPrivateCleanup.steps (bank u))) + 1 by ring]
    exact .cons (.goto (by simp [replay, he])) (sweep.trans ih)
  | @two q t l r n bs out u b h _ ih =>
    have he : C (entry label q t) = .choose (label (.inl (.sweep l 0 (heads t))))
        (label (.inl (.sweep r 0 (heads t)))) := by rw [entry, hr]; simp [rows, code, h]
    have sweep := linked_sweep P ports hp label resume C hr base (if b then r else l) t (bs ++ suffix)
    rw [show (n+1)*(2*d+2) + 1 + TeamPrivateCleanup.steps (bank u) =
      ((2*d+1) + (n*(2*d+2)+1+TeamPrivateCleanup.steps (bank u))) + 1 by ring]
    exact .cons (.goto (by cases b <;> simp [replay, he])) (sweep.trans ih)

/-- The total elementary time, including cleanup, is linear in the private input space
and native transition bound for fixed track count. -/
theorem run_cost_le {P : Table Q d} {n q t bs out u} (native : Run P n q t bs out u) :
    n * (2*d+2) + 1 + TeamPrivateCleanup.steps (bank u) ≤
      n * (3*d+2) + cells t + 2*d + 2 := by
  have h := native.cells_le
  rw [TeamPrivateCleanup.steps, bank_cells, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  calc
    _ ≤ n*(2*d+2)+1 + (cells t + n*d + d*2 + 1) := by omega
    _ = _ := by ring

end TeamPrivateFragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamPrivateInput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateInput

open VPVNP.RAMTape TeamPrivateTape

variable {g m : ℕ} {Γ R : Type*}

private theorem setRaw (x y : List Bool) (z : Fin g → List Bool) (w : List Bool) :
    Function.update (store x y z) .raw w = store w y z := by
  funext j; cases j <;> simp [store]

private theorem setScratch (x y : List Bool) (z : Fin g → List Bool) (w : List Bool) :
    Function.update (store x y z) .scratch w = store x w z := by
  funext j; cases j <;> simp [store]

private theorem setLane (x y : List Bool) (z : Fin g → List Bool) (i : Fin g) (w : List Bool) :
    Function.update (store x y z) (.lane i) w = store x y (Function.update z i w) := by
  funext j
  cases j with
  | raw | scratch => simp [store]
  | lane j => by_cases he : j = i <;> simp [store, he]

variable (enc : Bool → Fin g → Bool) (h : Option Bool)

private theorem reverse_run (xs acc : List Bool) (z : Fin g → List Bool) :
    StackRuns (code enc) (2*xs.length+1) (.reverse h) (store xs acc z)
      (.take h) (store [] (xs.reverse ++ acc) z) := by
  induction xs generalizing acc with
  | nil =>
    refine .cons (.pop rfl) ?_
    simp only [store, List.head?_nil, Option.elim_none, List.tail_nil, List.reverse_nil,
      List.nil_append, setRaw]
    exact .nil ..
  | cons b xs ih =>
    rw [List.length_cons, Nat.mul_succ, show 2*xs.length+2+1 = (2*xs.length+1)+1+1 by omega]
    refine .cons (.pop rfl) ?_
    simp only [store, List.head?_cons, Option.elim_some, List.tail_cons, setRaw]
    refine .cons (.push rfl) ?_
    simpa only [store, setScratch, List.reverse_cons, List.append_assoc, List.singleton_append]
      using ih (b :: acc)

private theorem spread_run (b : Bool) (scratch : List Bool) (z : Fin g → List Bool)
    (n : ℕ) (i : Fin (g+1)) (hn : i.val + n = g) :
    StackRuns (code enc) (n+1) (.spread h b i) (store [] scratch (filledLanes enc b z i.val))
      (.take h) (store [] scratch (fun j => enc b j :: z j)) := by
  induction n generalizing i with
  | zero =>
    have hi : i.val = g := by omega
    have hz : filledLanes enc b z i.val = fun j => enc b j :: z j := by
      funext j; simp [filledLanes, hi, j.isLt]
    rw [hz]
    exact .cons (.goto (by simp [code, hi])) (.nil ..)
  | succ n ih =>
    let j : Fin g := ⟨i.val, by omega⟩
    have hc : code enc (.spread h b i) = .push (.lane j) (enc b j) (.spread h b j.succ) := by
      simp [code, j.isLt, j]
    have hz : Function.update (filledLanes enc b z i.val) j (enc b j :: filledLanes enc b z i.val j) =
        filledLanes enc b z j.succ.val := by
      funext l
      by_cases hl : l = j
      · subst l; simp [filledLanes, j]
      · have hd : l.val ≠ i.val := fun he => hl (Fin.ext he)
        have he : l.val < i.val+1 ↔ l.val < i.val := by omega
        simp [filledLanes, hl, j, he]
    refine .cons (.push hc) ?_
    rw [setLane]
    simp only [store]
    rw [hz]
    exact ih j.succ (by dsimp [j]; omega)

private theorem take_run (xs : List Bool) (z : Fin g → List Bool) :
    StackRuns (code enc) ((g+2)*xs.length+1) (.take h) (store [] xs z)
      (.done h) (store [] [] (fun j => (xs.map (fun b => enc b j)).reverse ++ z j)) := by
  induction xs generalizing z with
  | nil =>
    refine .cons (.pop rfl) ?_
    simp only [store, List.head?_nil, List.tail_nil, Option.elim_none, setScratch,
      List.map_nil, List.reverse_nil, List.nil_append]
    exact .nil ..
  | cons b xs ih =>
    have hs := spread_run enc h b xs z g 0 (by simp)
    have hz : filledLanes enc b z 0 = z := by funext j; simp [filledLanes]
    rw [Fin.val_zero, hz] at hs
    have hr := hs.trans (ih (fun j => enc b j :: z j))
    rw [List.length_cons, Nat.mul_succ, show (g+2)*xs.length+(g+2)+1 =
      (g+1 + ((g+2)*xs.length+1))+1 by omega]
    refine .cons (.pop rfl) ?_
    simpa only [store, List.head?_cons, List.tail_cons, Option.elim_some, setScratch,
      List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using hr

/-- The first bit is retained in control and all remaining bits occur in their original order
in every lane. Both unbounded auxiliary stacks are empty on return. -/
theorem runs (bs : List Bool) :
    StackRuns (code enc) (steps g bs) .start (store bs [] (fun _ => []))
      (.done bs.head?) (store [] [] (fun j => bs.tail.map (fun b => enc b j))) := by
  have r := reverse_run enc bs.head? bs.tail [] (fun _ => [])
  have t := take_run enc bs.head? bs.tail.reverse (fun _ => [])
  simp only [List.append_nil, List.length_reverse, List.map_reverse, List.reverse_reverse] at r t
  have he : steps g bs = ((2*bs.tail.length+1)+((g+2)*bs.tail.length+1))+1 := by
    unfold steps; ring
  rw [he]
  refine .cons (.pop rfl) ?_
  simpa only [store, setRaw] using r.trans t

/-- Every stack used by the loader has a distinct physical port. -/
theorem ports_injective (i : Fin m) : Function.Injective (ports (g := g) i) := by
  intro p q h
  cases p <;> cases q <;> simp_all [ports]

/-- Initial head bits agree with the native tape input, including its empty case. -/
theorem headBits_eq (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (bs : List Bool) :
    headBits a digit i bs.head? = heads (tracks a (input a.blank digit i bs)) := by
  funext j
  obtain ⟨⟨t, k⟩, rfl⟩ := finProdFinEquiv.surjective j
  by_cases he : t = i <;>
    simp [headBits, heads, tracks, input, SymbolTape.track, he, a.blank_bits, List.head?_map]

private theorem loaded_at (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (bs : List Bool)
    (j : Port g) :
    loaded a digit i bs (ports i j) =
      store [] [] (fun k => bs.tail.map (fun b => a.bits (digit b) k)) j := by
  cases j with
  | raw | scratch => rfl
  | lane k =>
    cases bs <;> simp [loaded, ports, store, bank, tracks, input, SymbolTape.track, List.map_map,
      Function.comp_def]

private theorem loaded_outside (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (bs : List Bool)
    (p : NativePort m g) (hp : ∀ j, ports i j ≠ p) :
    loaded a digit i bs p = initial bs p := by
  rcases p with (b | ⟨k, side⟩)
  · cases b
    · exact (hp .raw rfl).elim
    · rfl
  · obtain ⟨⟨t, j⟩, rfl⟩ := finProdFinEquiv.surjective k
    by_cases ht : t = i
    · subst t
      cases side
      · simp [loaded, initial, bank, tracks, input, SymbolTape.track]
      · exact (hp (.lane j) rfl).elim
    · cases side <;> simp [loaded, initial, bank, tracks, input, SymbolTape.track, ht]

/-- Link the loader to an arbitrary native simulator entry. On every raw binary string its
deterministic run prepares exactly the native input tapes and scanned bits in linear time. -/
theorem native_runs (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (bs : List Bool)
    (target : StackCode (NativePort m g) R) (label : State g → R)
    (entry : (Fin (m*g) → Bool) → R)
    (rows : ∀ q, ((code (fun b => a.bits (digit b))) q).returns = false →
      target (withHead a digit i label entry q) =
        ((code (fun b => a.bits (digit b))) q).rename (ports i) (withHead a digit i label entry)) :
    StackRuns target (steps g bs) (label .start) (initial bs)
      (entry (heads (tracks a (input a.blank digit i bs)))) (loaded a digit i bs) := by
  have r := (runs (fun b => a.bits (digit b)) bs).lift (ports i) (ports_injective i)
    (withHead a digit i label entry) (initial bs) rows
  have hin (p : Port g) : initial bs (ports i p) = store bs [] (fun _ => []) p := by
    cases p <;> rfl
  rw [installStacks_eq (ports_injective i) _ _ hin, installStacks_frame (ports_injective i)
    (loaded_at a digit i bs) (loaded_outside a digit i bs)] at r
  simpa only [withHead, headBits_eq] using r

end TeamPrivateInput

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeWordISA
section

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord

open RAMTape BurstRAM BurstRAM.PrivateRAM

attribute [instance] Kernel.decK Kernel.finK Kernel.decQ Kernel.finQ

theorem Kernel.accepts_iff {op : BinaryOp} (k : Kernel op) (q : k.Q) :
    k.accepts q = true ↔ k.code q = .halt true := by
  cases h : k.code q with
  | halt b => cases b <;> simp [Kernel.accepts, h]
  | push | pop | goto | choose => simp [Kernel.accepts, h]

theorem wordKernel_entry (op : BinaryOp) :
    (wordKernel op).accepts (wordKernel op).entry = false := by cases op <;> rfl

end TapeWord

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeWordISAStage
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open TapeWord BurstRAM PrivateRAM

variable {r k w : ℕ} {op : BinaryOp}

private theorem kernelPort_inj (routine : Kernel op) :
    Function.Injective (kernelPort (r := r) (k := k) routine) := by
  intro i j h
  apply routine.index_injective
  exact Fin.ext (congrArg (Fin.val : Fin 16 → ℕ) (Port.work.inj h))

private theorem kernel_safe (routine : Kernel op) (i : routine.K) :
    copySafe (kernelPort (r := r) (k := k) routine i) := by
  have h := (routine.index i).isLt
  constructor <;> intro he <;> apply Port.work.inj at he <;>
    apply congrArg Fin.val at he <;> change (routine.index i).val = _ at he <;> omega

private theorem reg_safe (i : Fin r) : copySafe (Port.reg i : Port r k) := by simp [copySafe]

private theorem install_operands (routine : Kernel op) (s : Stacks (Port r k)) (x y : List Bool)
    (h : ∀ i, s (.work i) = []) :
    installStacks (kernelPort routine) s (operandStacks routine.lhs routine.rhs x y) =
      Function.update (Function.update s (kernelPort routine routine.lhs) x)
        (kernelPort routine routine.rhs) y := by
  let p : routine.K → Port r k := kernelPort routine
  have hi : Function.Injective p := kernelPort_inj routine
  change installStacks p s _ = Function.update (Function.update s (p routine.lhs) x) (p routine.rhs) y
  funext j
  by_cases hm : ∃ i, p i = j
  · obtain ⟨i, rfl⟩ := hm
    rw [installStacks_at hi]
    have hpi : s (p i) = [] := h _
    by_cases he : i = routine.lhs
    · subst i
      simp [operandStacks, Function.update_of_ne (hi.ne routine.lhs_ne_rhs)]
    · by_cases hf : i = routine.rhs
      · subst i
        simp [operandStacks, he]
      · simp [operandStacks, he, hf, Function.update_of_ne (hi.ne he), Function.update_of_ne (hi.ne hf), hpi]
  · have hl : j ≠ p routine.lhs := fun he => hm ⟨_, he.symm⟩
    have hr : j ≠ p routine.rhs := fun he => hm ⟨_, he.symm⟩
    rw [installStacks_outside _ _ (not_exists.mp hm), Function.update_of_ne hr, Function.update_of_ne hl]

private theorem clear_result (routine : Kernel op) (final : Stacks routine.K)
    (s : Stacks (Port r k)) (hwork : ∀ i, s (.work i) = []) (dst : Fin r) (value : List Bool) :
    cleared (workPorts r k) (Function.update (installStacks (kernelPort routine) s final) (.reg dst) value) =
      Function.update s (.reg dst) value := by
  funext j
  by_cases hm : j ∈ workPorts r k
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
    simp [cleared, hm, hwork]
  · simp only [cleared, hm, ↓reduceIte]
    by_cases he : j = .reg dst
    · subst j
      simp
    · rw [Function.update_of_ne he, Function.update_of_ne he]
      exact installStacks_outside _ _ fun i eq => hm (List.mem_ofFn.mpr ⟨_, eq⟩)

/-- Every binary opcode restores the architectural bank with exactly its
destination register updated. The bound covers staging, arithmetic, writeback
and cleanup of all sixteen work stacks, even for division by zero. -/
theorem binary_runs (op : BinaryOp) (dst lhs rhs : Fin r) (pub : Fin k → Word w)
    (persistent : Word w) (reg : Fin r → Word w) (log : WriteLog w) :
    ∃ t ≤ 100 * (w + 1)^2, (binary op dst lhs rhs).Runs t (bank pub persistent reg log)
      (bank pub persistent (Function.update reg dst (op.eval (reg lhs) (reg rhs))) log) := by
  let routine := wordKernel op
  let p : routine.K → Port r k := kernelPort routine
  have hi : Function.Injective p := kernelPort_inj routine
  have safe : ∀ i, copySafe (p i) := kernel_safe routine
  let s := bank pub persistent reg log
  let a := reg lhs
  let b := reg rhs
  let s₁ := Function.update s (p routine.lhs) (wordBits a)
  let s₂ := Function.update s₁ (p routine.rhs) (wordBits b)
  have h1 : (loadOperand (.reg lhs) (p routine.lhs)).Runs (7*w+3) s s₁ := by
    simpa [s, s₁, p, kernelPort, bank, a] using loadOperand_runs (src := .reg lhs) (dst := p routine.lhs)
      (by simp [p, kernelPort]) (reg_safe _) (safe _) s rfl rfl
  have h₁ : p routine.rhs ≠ p routine.lhs := hi.ne routine.lhs_ne_rhs.symm
  have s14 : s₁ (.work 14) = [] := Function.update_of_ne (safe _).1.symm ..
  have s15 : s₁ (.work 15) = [] := Function.update_of_ne (safe _).2.symm ..
  have h2 : (loadOperand (.reg rhs) (p routine.rhs)).Runs (7*w+3) s₁ s₂ := by
    have hs : s₁ (.reg rhs) = wordBits b := Function.update_of_ne (by simp [p, kernelPort]) ..
    have hd : s₁ (p routine.rhs) = [] := Function.update_of_ne h₁ ..
    simpa only [hs, hd, List.length_nil, Nat.zero_add, length_wordBits] using
      loadOperand_runs (src := .reg rhs) (dst := p routine.rhs) (by simp [p, kernelPort])
        (reg_safe _) (safe _) s₁ s14 s15
  obtain ⟨n, q, final, hn, run, hexit, hout, hbound⟩ := routine.run a b
  let s₃ := installStacks p s final
  have h3 : (arithmeticKernel op).Runs n s₂ s₃ := by
    have hr := FiniteRoutine.runs_ofStackCode hi (normal := routine.accepts) (wordKernel_entry op)
      ((routine.accepts_iff _).mpr hexit) (fun u hu => by rw [(routine.accepts_iff _).mp hu]; rfl) s run
    rw [install_operands routine s _ _ (fun _ => rfl)] at hr
    exact hr
  have hread : s₃ (p routine.out) = wordBits (op.eval a b) :=
    (installStacks_at hi s final _).trans hout
  have hdst : s₃ (.reg dst) = wordBits (reg dst) :=
    installStacks_outside _ _ (by simp [p, kernelPort])
  have h14 : s₃ (.work 14) = [] := installStacks_outside _ _ (fun i => (safe i).1)
  have h15 : s₃ (.work 15) = [] := installStacks_outside _ _ (fun i => (safe i).2)
  let s₄ := Function.update s₃ (.reg dst) (wordBits (op.eval a b))
  have h4 : (loadOperand (p routine.out) (.reg dst)).Runs (8*w+3) s₃ s₄ := by
    have hr := loadOperand_runs (src := p routine.out) (dst := .reg dst) (by simp [p, kernelPort])
      (safe _) (reg_safe _) s₃ h14 h15
    rw [hread, hdst, length_wordBits, length_wordBits] at hr
    convert hr using 1
    omega
  have hspace (j : Port r k) (hj : j ∈ workPorts r k) : (s₄ j).length ≤ w := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
    change ((Function.update s₃ (.reg dst) _) (.work i)).length ≤ w
    rw [Function.update_of_ne (by simp)]
    by_cases hm : ∃ u, p u = .work i
    · obtain ⟨u, he⟩ := hm
      rw [← he, show s₃ (p u) = final u from installStacks_at hi ..]
      exact hbound u
    · rw [show s₃ (.work i) = s (.work i) from installStacks_outside _ _ (not_exists.mp hm)]
      exact Nat.zero_le _
  obtain ⟨m, hm, h5⟩ := clearList_runs (workPorts r k) s₄ w hspace
  have htarget : cleared (workPorts r k) s₄ =
      bank pub persistent (Function.update reg dst (op.eval a b)) log :=
    (clear_result routine final s (fun _ => rfl) dst _).trans (bank_updateReg ..)
  rw [htarget] at h5
  have result := (((h1.followedBy h2).followedBy h3).followedBy h4).followedBy h5
  refine ⟨_, ?_, result⟩
  simp only [workPorts, List.length_ofFn] at hm
  ring_nf at hn ⊢
  omega

end RAMTape.ISA

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapePublicExprArithmetic
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.PublicExprMachine

open BurstRAM PrivateRAM LiveProgram

variable {r k w : ℕ}

theorem subtract_runs (dst a b : Fin r) (pub : Fin k → Word w) (persist : Word w)
    (rs : Fin r → Word w) (log : WriteLog w) :
    ∃ t ≤ 150*(w+1)^2, (subtract dst a b).Runs t (ISA.bank pub persist rs log)
      (ISA.bank pub persist (Function.update rs dst (packed w ((rs a).val-(rs b).val))) log) := by
  let s := ISA.bank pub persist rs log
  have cmp := ISA.compareRegs_run .lt a b pub persist rs log
  let branch := Routine.popCase (ISA.Port.work 0) (Routine.halt false)
    (ISA.binary (k := k) .sub dst a b).body (ISA.loadLiteral 0 dst).body
  have back (bit : Bool) : Function.update (Function.update s (.work 0) [bit]) (.work 0) [] = s := by
    rw [Function.update_idem]
    exact Function.update_eq_self ..
  by_cases h : (rs a).val < (rs b).val
  · have hb : TapeWord.Comparison.Op.lt.eval (rs a) (rs b) = true := decide_eq_true h
    rw [hb] at cmp
    have val : (rs a).val - (rs b).val = 0 := Nat.sub_eq_zero_of_le h.le
    rw [val]
    have put := ISA.loadLiteral_run 0 dst pub persist rs log
    have select : branch.Runs ((8*w+3)+1) (Function.update s (.work 0) [true]) _ :=
      Routine.runs_popCase_true _ _ _ _ (Function.update_self ..) (by rw [back]; exact put)
    refine ⟨_, ?_, FiniteRoutine.Runs.followedBy cmp (b := .ofRoutine branch) select⟩
    nlinarith only [Nat.zero_le w, Nat.zero_le (w*w)]
  · have hb : TapeWord.Comparison.Op.lt.eval (rs a) (rs b) = false := decide_eq_false h
    rw [hb] at cmp
    obtain ⟨u, hu, hr⟩ := ISA.binary_runs .sub dst a b pub persist rs log
    have he : BinaryOp.sub.eval (rs a) (rs b) = packed w ((rs a).val-(rs b).val) := by
      apply Fin.ext
      change ((2^w - (rs b).val + (rs a).val) % 2^w) = _
      have hlt := (rs b).isLt
      have hadd : 2^w - (rs b).val + (rs a).val = ((rs a).val-(rs b).val)+2^w := by omega
      rw [hadd, Nat.add_mod_right]
      rfl
    rw [he] at hr
    have select : branch.Runs (u+1) (Function.update s (.work 0) [false]) _ :=
      Routine.runs_popCase_false _ _ _ _ (Function.update_self ..) (by rw [back]; exact hr)
    refine ⟨_, ?_, FiniteRoutine.Runs.followedBy cmp (b := .ofRoutine branch) select⟩
    nlinarith only [hu, Nat.zero_le w, Nat.zero_le (w*w)]

theorem Arithmetic.runs (op : Arithmetic) (dst a b : Fin r) (pub : Fin k → Word w)
    (persist : Word w) (rs : Fin r → Word w) (log : WriteLog w) :
    ∃ t ≤ 150*(w+1)^2, (op.code dst a b).Runs t (ISA.bank pub persist rs log)
      (ISA.bank pub persist (Function.update rs dst (packed w (op.eval (rs a).val (rs b).val))) log) := by
  cases op with
  | add =>
    obtain ⟨t, ht, hr⟩ := ISA.binary_runs .add dst a b pub persist rs log
    exact ⟨t, ht.trans (Nat.mul_le_mul_right _ (by decide)), hr⟩
  | sub => exact subtract_runs ..
  | mul =>
    obtain ⟨t, ht, hr⟩ := ISA.binary_runs .mul dst a b pub persist rs log
    exact ⟨t, ht.trans (Nat.mul_le_mul_right _ (by decide)), hr⟩

end RAMTape.PublicExprMachine

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeISAPrepare
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM TapeWord

variable {v w p r k : ℕ}

private theorem loadReg_at (pub : Fin k → Word w) (c : LogConfig w p r) (src : Port r k) (dst : Fin r)
    (v : Word w) (hd : src ≠ .reg dst) (hs : copySafe src) (he : configBank pub c src = wordBits v) :
    (loadOperand src (.reg dst)).Runs (8*w + 3) (configBank pub c)
      (bank pub c.persistent (Function.update c.reg dst v) c.writes) := by
  have h := loadOperand_runs hd hs (by simp [copySafe]) (configBank pub c) rfl rfl
  rw [he] at h
  change (loadOperand src (.reg dst)).Runs ((wordBits (c.reg dst)).length + 7*(wordBits v).length+3)
    (configBank pub c) (Function.update (bank pub c.persistent c.reg c.writes) (.reg dst) (wordBits v)) at h
  rw [bank_updateReg, length_wordBits, length_wordBits] at h
  convert h using 1
  omega

private theorem basic_bound (w n : ℕ) : 100 * (w + 1)^2 ≤ prepareBound w n :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

private theorem linear_bound (w n : ℕ) : 26*w+11 ≤ prepareBound w n :=
  (by nlinarith [Nat.zero_le (w^2)] : 26*w+11 ≤ 100*(w+1)^2).trans (basic_bound ..)

private theorem private_bound (a : Word w) (log : WriteLog w) :
    17*w+8+AddressLog.loadCost a log ≤ prepareBound w log.length := by
  apply (loadPrivate_cost_le a log).trans
  unfold prepareBound
  ring_nf
  omega

theorem prepare_runs (i : Instr v p r k) (pub : Fin k → Word w) (c : LogConfig w p r) :
    ∃ t ≤ prepareBound w c.writes.length, (prepare i).Runs t (configBank pub c) (preparedBank i pub c) := by
  have hlin := linear_bound w c.writes.length
  cases i with
  | constant dst val pc => exact ⟨_, by omega, loadLiteral_run ..⟩
  | publicWord dst j pc => exact ⟨_, by omega, loadReg_at pub c (.pub j) dst (pub j)
      (by simp) (by simp [copySafe]) rfl⟩
  | stateWord dst pc => exact ⟨_, by omega, loadReg_at pub c .persistent dst c.persistent
      (by simp) (by simp [copySafe]) rfl⟩
  | copy dst src pc =>
    by_cases h : src = dst
    · subst src
      refine ⟨1, by omega, ?_⟩
      simpa [prepare, preparedBank, jumpTest, post, configBank, FiniteRoutine.ret, FiniteRoutine.ofRoutine] using
        Routine.runs_ret (configBank pub c)
    · refine ⟨8*w+3, by omega, ?_⟩
      simpa only [prepare, h, ↓reduceIte, preparedBank, jumpTest, post, configBank] using
        loadReg_at pub c (.reg src) dst (c.reg src) (by simpa using h) (by simp [copySafe]) rfl
  | binary op dst x y pc =>
    obtain ⟨t, ht, hr⟩ := binary_runs op dst x y pub c.persistent c.reg c.writes
    exact ⟨t, ht.trans (basic_bound ..), hr⟩
  | loadPrivate dst addr pc => exact ⟨_, private_bound .., loadPrivate_run ..⟩
  | storePrivate addr src pc => exact ⟨_, hlin, storePrivate_run ..⟩
  | jumpEq x y yes no => exact ⟨_, by omega, compareRegs_run .eq x y pub c.persistent c.reg c.writes⟩
  | jumpLt x y yes no => exact ⟨_, by omega, compareRegs_run .lt x y pub c.persistent c.reg c.writes⟩
  | choose | readExternal | writeExternal | returnState | accept | reject =>
    exact ⟨1, by omega, Routine.runs_ret _⟩

end RAMTape.ISA

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamProbeEmit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamProbeEmit

open VPVNP BurstRAM RAMTape RAMSerialization

variable {w H : ℕ}

/-- Both physical emissions are exactly the old read/write pair of the widened logical probe. -/
theorem halves_eq_pair (z : Operand → Word w) :
    [half (widen ∘ z) false, half (widen ∘ z) true] =
      TeamTapeSorting.wordPair (widenRecord (probe z)) (probeFits z) := by
  have hf := (probeFits z).1
  change 2*(z .address).val+1 < 2^(w+1) at hf
  simp only [TeamTapeSorting.wordPair, List.cons.injEq, and_true]
  constructor <;> apply WordRecord.record_injective <;>
    simp [half, probe, widenRecord, widen, WordRecord.record, WordRecord.ofRecord,
      TeamRecords.inputRecord, TeamRecords.outputRecord,
      Nat.mod_eq_of_lt (show 2*(z .address).val < 2^(w+1) by omega), Nat.mod_eq_of_lt hf]

private theorem widenAll_runs (ks : List Operand) (z : Operand → Word w) (s : Stacks Port)
    (hz : ∀ k, s (.operand k) = BurstRAM.wordBits (z k)) (ht : s .temp = [])
    (hold : ∀ k, (s (.lifted k)).length ≤ w+1) :
    ∃ t ≤ ks.length*(6*w+5)+1, (extendAll .temp Port.operand Port.lifted ks).Runs t s (widenedBank ks z s) := by
  induction ks generalizing s with
  | nil =>
    have he : widenedBank [] z s = s := by funext k; cases k <;> simp [widenedBank]
    exact ⟨1, by simp, he.symm ▸ Routine.runs_ret s⟩
  | cons k ks ih =>
    let u := Function.update s (.lifted k) (BurstRAM.wordBits (widen (z k)))
    have head := extendWord_runs (.operand k) (.lifted k) .temp (by simp) (by simp) (by simp) s ht
    rw [hz, length_wordBits, ← wordBits_widen] at head
    have hu (i) : u (.operand i) = BurstRAM.wordBits (z i) := by simpa [u] using hz i
    have hlen (i) : (u (.lifted i)).length ≤ w+1 := by
      by_cases hi : i = k
      · simp [u, hi]
      · simpa [u, hi] using hold i
    obtain ⟨t, htime, tail⟩ := ih u hu (by simpa [u] using ht) hlen
    have hbank : widenedBank ks z u = widenedBank (k::ks) z s := by
      funext p
      cases p with
      | lifted i => by_cases hi : i=k <;> simp [widenedBank, u, hi]
      | _ => simp [widenedBank, u]
    rw [hbank] at tail
    refine ⟨_, ?_, head.followedBy tail⟩
    rw [List.length_cons, Nat.succ_mul ks.length (6*w+5)]; have := hold k; omega

private theorem mem_operands (k : Operand) : k ∈ operands := by cases k <;> decide

/-- Explicit deterministic bound and postcondition for appending the read of the old word
and write of the new word. The same four RAM inputs remain available on return. -/
theorem runs {hw : 2 ≤ w+1} {z : Operand → Word w} {rs : List (WordRecord (w+1))}
    {s : Stacks Port} (hs : Staged hw H z rs s) (free : rs.length+2 ≤ 4*H) :
    ∃ t out, t ≤ 154*w+207 ∧ program.Runs t s out ∧
      Staged hw H z (rs ++ TeamTapeSorting.wordPair (widenRecord (probe z)) (probeFits z)) out := by
  obtain ⟨t, htime, lift⟩ := widenAll_runs operands z s hs.operands hs.scratch hs.work
  let u := widenedBank operands z s
  have ready : Ready hw H (widen ∘ z) rs u :=
    ⟨fun k => by simp [u, widenedBank, mem_operands], hs.buffer, hs.fields⟩
  have hbound := (probeFits z).1
  change 2*(z .address).val+1 < 2^(w+1) at hbound
  obtain ⟨n, mid, hn, one, hm, preserved, htmp⟩ :=
    emitHalf_runs (phase := false) ready (by change 2*(z .address).val+0 < 2^(w+1); omega) (by omega)
  obtain ⟨m, out, hm', two, hend, hsaved, htmp'⟩ :=
    emitHalf_runs (phase := true) hm hbound (by simp; omega)
  have he : (rs ++ [half (widen ∘ z) false]) ++ [half (widen ∘ z) true] =
      rs ++ TeamTapeSorting.wordPair (widenRecord (probe z)) (probeFits z) := by
    rw [← halves_eq_pair, List.append_assoc]; rfl
  rw [he] at hend
  refine ⟨_, out, ?_, lift.followedBy (one.followedBy two), ?_⟩
  · change t ≤ 4*(6*w+5)+1 at htime; omega
  · exact ⟨fun k => (hsaved k).trans ((preserved k).trans (hs.operands k)),
      htmp'.trans (htmp.trans hs.scratch), fun k => by rw [hend.lifted k, length_wordBits],
      hend.buffer, hend.fields⟩

end TeamProbeEmit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamBurstProbeStep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstProbeStep

open VPVNP RAMTape BurstRAM RAMSerialization TeamProbeEmit

variable {w H : ℕ}

/-- The post-guess machine emits exactly the read and write halves, collects the old
word in reverse, clears both guess operands, advances both counters modulo the word
range, and preserves the four caller stacks. -/
theorem runs {hw : 2 ≤ w+1} {a tick : Word w} {rs : List (WordRecord (w+1))}
    {rev : List Bool} {s : Stacks Port} (ready : Ready hw H a tick rs rev s)
    (old : Word w) (free : rs.length+2 ≤ 4*H) :
    ∃ n out, n ≤ 200*w+230 ∧ program.Runs n (Function.update s (word .before) (BurstRAM.wordBits old)) out ∧
      Ready hw H (next a) (next tick) (rs++pair a tick old) ((BurstRAM.wordBits old).reverse++rev) out ∧
      out .marks = s .marks ∧ out .width = s .width ∧ out .saved = s .saved ∧
      out .privateInput = s .privateInput := by
  let g := Function.update s (word .before) (BurstRAM.wordBits old)
  let u := Function.update g (word .after) (BurstRAM.wordBits old)
  have hg : g (word .before) = BurstRAM.wordBits old := Function.update_self ..
  have copy := TeamWords.assign_runs (word .before) (word .after) tmp (by decide) (by decide)
    (by decide) g ready.scratch
  rw [hg, length_wordBits, show g (word .after) = [] from ready.after] at copy
  have staged : Staged hw H (operands a tick old) rs (u ∘ Port.probe) := by
    refine ⟨?_,ready.scratch,ready.lifted,ready.buffer,ready.fields⟩
    intro i
    cases i with
    | address => exact ready.address
    | tick => exact ready.time
    | before => exact hg
    | after => exact Function.update_self (word .after) (BurstRAM.wordBits old) g
  obtain ⟨n,emitted,hn,emitRun,endStage⟩ := TeamProbeEmit.runs staged free
  let v := installStacks Port.probe u emitted
  have inj : Function.Injective Port.probe := fun _ _ he => Port.probe.inj he
  have inside : v ∘ Port.probe = emitted := funext (installStacks_at inj u emitted)
  have outside {p : Port} (hp : ∀ i, Port.probe i ≠ p) : v p = u p :=
    installStacks_outside u emitted hp
  have emit := TeamProbeEmit.program.runs_onPorts inj u emitRun
  rw [installStacks_eq inj u (u ∘ Port.probe) (fun _ => rfl)] at emit
  rw [← inside] at endStage
  have oldV : v (word .before) = BurstRAM.wordBits old := endStage.operands .before
  have afterV : v (word .after) = BurstRAM.wordBits old := endStage.operands .after
  have revV : v .privateReverse = rev := (outside (by simp)).trans ready.bytes
  let r := Function.update (Function.update v (word .before) []) .privateReverse ((BurstRAM.wordBits old).reverse++rev)
  have collect := EvaluatorRadixDivision.reverseOnto_runs (src := word .before) (dst := .privateReverse)
    (by decide) v r rfl (by simp [r, oldV, revV]) (fun k hk hd => by simp [r, hk, hd])
  rw [oldV, length_wordBits] at collect
  let cleared := Function.update r (word .after) []
  have clear := SliceArithmetic.CallClear.clear_runs (word .after) r
  rw [show r (word .after) = BurstRAM.wordBits old from afterV, length_wordBits] at clear
  let bumped := Function.update cleared (word .address) (BurstRAM.wordBits (next a))
  let out := Function.update bumped (word .tick) (BurstRAM.wordBits (next tick))
  have ha := increment_runs (word .address) tmp (by decide) cleared a
    (endStage.operands .address) endStage.scratch
  have ht := increment_runs (word .tick) tmp (by decide) bumped tick
    (endStage.operands .tick) endStage.scratch
  refine ⟨_, out, ?_, (copy.followedBy emit).followedBy ((collect.followedBy clear).followedBy
    (ha.followedBy ht)), ?_, outside (by simp), outside (by simp), outside (by simp), outside (by simp)⟩
  · simp only [List.length_nil]; omega
  · exact ⟨by simp [out, bumped, word], by simp [out], by simp [out, bumped, cleared, r, word],
      by simp [out, bumped, cleared, word], by simp [out, bumped, cleared, r, word],
      endStage.scratch, endStage.work, endStage.buffer, endStage.fields⟩

end TeamBurstProbeStep

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamGuessReplay
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamGuessWord

open VPVNP.RAMTape TeamPrivateFragment

variable {K Q : Type} [DecidableEq K]

private theorem collect (target : StackCode K Q) (ports : Port → K) (hp : Function.Injective ports)
    (labels : State → Q) (base : Stacks K) (rows : ∀ q, q ≠ .done → target (labels q) = (code q).rename ports labels)
    (w data saved out suffix : List Bool) (len : data.length = w.length) :
    StackRuns (replay target) (4*w.length+1) (labels .scan, data++suffix) (installStacks ports base (bank w saved out))
      (labels .restore, suffix) (installStacks ports base (bank [] (w.reverse++saved) (data.reverse++out))) := by
  induction w generalizing data saved out with
  | nil =>
    have he : data = [] := List.length_eq_zero_iff.mp len
    subst data
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, List.nil_append, List.reverse_nil]
    refine .cons (.pop (k := ports .width) (f := fun b => (labels (b.elim .restore .save), suffix)) ?_) ?_
    · simp [replay, rows .scan (by decide), code, Function.comp_def]
    · simp only [installStacks_at hp, bank, List.head?_nil, List.tail_nil, Option.elim_none, installStacks_update hp, set_bank]
      exact .nil ..
  | cons a w ih =>
    cases data with
    | nil => simp at len
    | cons b data =>
      have step := ih data (a::saved) (b::out) (by simpa using len)
      rw [List.length_cons, show 4*(w.length+1)+1 = ((((4*w.length+1)+1)+1)+1)+1 by omega]
      let rest := data++suffix
      change StackRuns (replay target) _ (labels .scan, b::rest) _ _ _
      refine .cons (.pop (k := ports .width) (f := fun z => (labels (z.elim .restore .save), b::rest)) ?_) ?_
      · simp [replay, rows .scan (by decide), code, Function.comp_def]
      simp only [installStacks_at hp, bank, List.head?_cons, List.tail_cons, Option.elim_some,
        installStacks_update hp, set_bank]
      refine .cons (.push (k := ports .saved) (b := a) (q' := (labels .choose, b::rest)) ?_) ?_
      · simp [replay, rows (.save a) (by simp), code]
      simp only [installStacks_at hp, bank, installStacks_update hp, set_bank]
      refine .cons (.goto (q' := (labels (.write b), rest)) ?_) ?_
      · cases b <;> simp [replay, rows .choose (by decide), code]
      refine .cons (.push (k := ports .out) (b := b) (q' := (labels .scan, rest)) ?_) ?_
      · simp [replay, rows (.write b) (by simp), code]
      simp only [installStacks_at hp, bank, installStacks_update hp, set_bank, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact step

/-- The real choice tape spells the old word in reverse push order. The template word is
restored and exactly those bits are consumed before the caller regains control. -/
theorem replay_runs (target : StackCode K Q) (ports : Port → K) (hp : Function.Injective ports)
    (labels : State → Q) (base : Stacks K) (rows : ∀ q, q ≠ .done → target (labels q) = (code q).rename ports labels)
    (w value suffix : List Bool) (len : value.length = w.length) :
    StackRuns (replay target) (6*w.length+2) (labels .scan, value.reverse++suffix)
      (installStacks ports base (bank w [] [])) (labels .done, suffix)
      (installStacks ports base (bank w [] value)) := by
  have start := collect target ports hp labels base rows w value.reverse [] [] suffix (by simpa using len)
  have restore := (restore_run [] w.reverse value).lift ports hp labels base
    (fun q h => rows q (fun e => by subst q; contradiction))
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at start restore
  have h := start.trans (replay_segment restore suffix)
  simpa only [show 4*w.length+1+(2*w.length+1) = 6*w.length+2 by omega] using h

end TeamGuessWord

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamPrivateCall
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateCall

open TeamPrivateTape TeamPrivateFragment VPVNP.RAMTape
open VPVNP.BurstRAM (Word)

variable {Q Γ S : Type*} {w m g d : ℕ}

/-- Successful native replay yields an exact bounded path with all private choices. -/
theorem evaluate_spec {P : Table Q d} {fuel q t bits out u}
    (h : evaluate P fuel q t bits = some (out,u)) :
    ∃ n < fuel, Run P n q t bits out u := by
  induction fuel generalizing q t bits with
  | zero => simp [evaluate] at h
  | succ f ih =>
    cases ht : P q (heads t) with
    | halt a s =>
      by_cases hb : bits = []
      · subst bits
        obtain ⟨rfl, rfl⟩ : (if a then some s else none) = out ∧ t = u := by simpa [evaluate, ht] using h
        exact ⟨0, Nat.zero_lt_succ _, .stop ht⟩
      · simp [evaluate, ht, hb] at h
    | one c =>
      obtain ⟨n, hn, hr⟩ := ih (by simpa [evaluate, ht] using h)
      exact ⟨n+1, Nat.succ_lt_succ hn, .one ht hr⟩
    | two l r =>
      cases bits with
      | nil => simp [evaluate, ht] at h
      | cons b bs =>
        obtain ⟨n, hn, hr⟩ := ih (by simpa [evaluate, ht] using h)
        exact ⟨n+1, Nat.succ_lt_succ hn, .two b ht hr⟩

/-- Every native path is accepted by the choice-tape decoder at all sufficient clocks. -/
theorem evaluate_of_run {P : Table Q d} {n q t bits out u} (r : Run P n q t bits out u)
    {fuel : ℕ} (hf : n < fuel) : evaluate P fuel q t bits = some (out,u) := by
  induction r generalizing fuel with
  | stop h => cases fuel <;> simp_all [evaluate]
  | one h _ ih => cases fuel <;> simp_all [evaluate]
  | two b h _ ih => cases fuel <;> simp_all [evaluate]

/-- Input preparation uses exactly the advertised word width per probe. -/
theorem inputBits_length (vs : List (Word w)) : (inputBits vs).length = vs.length * w := by
  induction vs with
  | nil => simp [inputBits]
  | cons v vs ih =>
    change (List.ofFn (fun i : Fin w => v.val.testBit i.val) ++ inputBits vs).length = (vs.length+1)*w
    rw [List.length_append, List.length_ofFn, ih, Nat.succ_mul, Nat.add_comm]

end TeamPrivateCall

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamPrivateCompiler
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateCompiler

open VPVNP.RAMTape TeamPrivateTape

variable {Q Γ : Type} {m g : ℕ}

/-- An actual native signed path compiles all the way from a raw input stack to a
signed return label, with its exact list of binary choices consumed. -/
theorem run_input (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (P : TapeTable Q Γ m)
    (start : Q) (bs : List Bool) {n choices sign u}
    (run : TeamPrivateFragment.Run (trackTable a P) n start (tracks a (input a.blank digit i bs))
      choices sign u) (suffix : List Bool) :
    StackRuns (TeamPrivateFragment.replay (code a digit i P start))
      (TeamPrivateInput.steps g bs + (n*(2*(m*g)+2)+1 + TeamPrivateCleanup.steps (bank u)))
      (Control.load .start, choices ++ suffix) (TeamPrivateInput.initial bs)
      (Control.result sign, suffix) (fun _ => []) := by
  let C := code a digit i P start
  have hload := TeamPrivateInput.native_runs a digit i bs C Control.load (launch start) (by
    intro q h
    cases q <;> first | rfl | simp [TeamPrivateInput.code] at h)
  let t := tracks a (input a.blank digit i bs)
  have hbody := TeamPrivateFragment.run_linked run Sum.inr Sum.inr_injective Control.run Control.result C
    (fun _ => rfl) (TeamPrivateInput.loaded a digit i bs) suffix
  have hbank : installStacks Sum.inr (TeamPrivateInput.loaded a digit i bs) (bank t) =
      TeamPrivateInput.loaded a digit i bs := installStacks_eq Sum.inr_injective _ _ (fun _ => rfl)
  have hclear : installStacks Sum.inr (TeamPrivateInput.loaded a digit i bs) (fun _ => []) =
      fun _ => [] := by
    funext k
    cases k with
    | inl b => rw [installStacks_outside (hl := fun _ => Sum.inr_ne_inl)]; rfl
    | inr p => rw [installStacks_at Sum.inr_injective]
  rw [hbank, hclear] at hbody
  exact (TeamPrivateFragment.replay_segment hload (choices ++ suffix)).trans hbody

/-- The exact elementary time for a compiled accepting path is linear in the binary
input length and native transition count for fixed tape count and alphabet width. -/
theorem run_input_cost_le (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (P : TapeTable Q Γ m)
    (start : Q) (bs : List Bool) {n choices sign u}
    (run : TeamPrivateFragment.Run (trackTable a P) n start (tracks a (input a.blank digit i bs))
      choices sign u) :
    TeamPrivateInput.steps g bs + (n*(2*(m*g)+2)+1 + TeamPrivateCleanup.steps (bank u)) ≤
      (2*g+4)*bs.length + n*(3*(m*g)+2) + 2*(m*g) + 5 := by
  have h := TeamPrivateFragment.run_cost_le run
  have hi := input_cells_le a digit i bs
  have hh : bs.tail.length ≤ bs.length := by simp
  calc
    _ ≤ ((g+4)*bs.length+3) + (n*(3*(m*g)+2) + bs.length*g + 2*(m*g)+2) := by
      apply Nat.add_le_add
      · exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hh) 3
      · omega
    _ = _ := by ring

end TeamPrivateCompiler

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamBurstProbeControl
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstProbe

open VPVNP RAMTape BurstRAM
open TeamBurstProbeStep (Port Ready next pair word)

theorem guessPorts_injective : Function.Injective guessPorts := by decide

variable {K R : Type}

/-- Correct links from the guesser's nonterminal states. -/
theorem guessRows (target : StackCode K R) (ports : Port → K) (label : LoopState → R)
    (resume : R) (hr : ∀ q, target (label q) = rows ports label resume q)
    (q : TeamGuessWord.State) (hq : q ≠ .done) :
    target (guessLabel label q) = (TeamGuessWord.code q).rename (ports ∘ guessPorts) (guessLabel label) := by
  cases q <;> first | exact (hq rfl).elim | exact hr _

variable [DecidableEq K]

private theorem linkedRun (r : FiniteRoutine Port) (target : StackCode K R)
    (ports : Port → K) (hp : Function.Injective ports) (label : r.State → R) (resume : R)
    (hr : ∀ q, target (label q) = (r.body.code q).rename ports (Option.elim · resume label))
    (base : Stacks K) {t : ℕ} {s u : Stacks Port} (run : r.Runs t s u) :
    StackRuns target t (label r.body.entry) (installStacks ports base s) resume (installStacks ports base u) := by
  apply run.lift ports hp (fun q => q.elim resume label) base
  rintro (_ | q) hn
  · contradiction
  · exact hr q

/-- Embedded deterministic emission returns to the next counter test. -/
theorem emitRun (target : StackCode K R) (ports : Port → K) (hp : Function.Injective ports)
    (label : LoopState → R) (resume : R) (hr : ∀ q, target (label q) = rows ports label resume q)
    (base : Stacks K) {t : ℕ} {s u : Stacks Port} (run : TeamBurstProbeStep.program.Runs t s u) :
    StackRuns target t (label (.emit TeamBurstProbeStep.program.body.entry)) (installStacks ports base s)
      (label .test) (installStacks ports base u) :=
  linkedRun TeamBurstProbeStep.program target ports hp (label ∘ LoopState.emit) (label .test)
    (fun q => hr (.emit q)) base run

/-- Embedded chronological byte reversal delivers the private input and clears the temporary
reverse stack, including on a zero-length burst. -/
theorem finishRun (target : StackCode K R) (ports : Port → K) (hp : Function.Injective ports)
    (label : LoopState → R) (resume : R) (hr : ∀ q, target (label q) = rows ports label resume q)
    (base : Stacks K) (s : Stacks Port) (rev : List Bool)
    (hrev : s .privateReverse = rev) (hempty : s .privateInput = []) :
    StackRuns target (2*rev.length+1) (label (.finish finish.body.entry)) (installStacks ports base s)
      resume (installStacks ports base (finalized s rev)) := by
  apply linkedRun finish target ports hp (label ∘ LoopState.finish) resume (fun q => hr (.finish q)) base
  have h := EvaluatorRadixDivision.reverseOnto_runs (src := Port.privateReverse) (dst := .privateInput)
    (by decide) s (finalized s rev) (by simp [finalized]) (by simp [finalized, hrev, hempty])
    (fun k h₁ h₂ => by simp [finalized, h₁, h₂])
  simpa only [finish, hrev] using h

theorem advance_succ {w : ℕ} (k : ℕ) (a : Word w) : advance (k+1) a = advance k (next a) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg next ih

variable {w H q : ℕ} {hw : 2 ≤ w+1} {a tick : Word w}
    {rs : List (RAMSerialization.WordRecord (w+1))} {rev : List Bool} {s : Stacks Port}

omit [DecidableEq K] in
theorem LoopReady.pop (r : LoopReady hw H a tick rs rev (q+1) s) :
    LoopReady hw H a tick rs rev q (afterPop s q) :=
  ⟨⟨r.step.address,r.step.time,r.step.before,r.step.after,r.step.bytes,r.step.scratch,r.step.lifted,
      r.step.buffer,r.step.fields⟩, Function.update_self .., r.width, r.saved, r.input⟩

/-- The counter test consumes exactly one physical symbol and enters the word guess. -/
theorem consumeMark (target : StackCode K R) (ports : Port → K) (hp : Function.Injective ports)
    (label : LoopState → R) (resume : R) (hr : ∀ q, target (label q) = rows ports label resume q)
    (base : Stacks K) (r : LoopReady hw H a tick rs rev (q+1) s) :
    StackRuns target 1 (label .test) (installStacks ports base s)
      (guessLabel label .scan) (installStacks ports base (afterPop s q)) := by
  have h := StackStep.pop (s := installStacks ports base s) (k := ports .marks) (hr .test)
  simp only [installStacks_at hp, r.marks, List.replicate_succ, List.head?_cons,
    List.tail_cons, Option.elim_some, installStacks_update hp] at h
  exact .cons h (.nil ..)

/-- The empty counter enters the final reversal without modifying any stack. -/
theorem emptyMark (target : StackCode K R) (ports : Port → K) (hp : Function.Injective ports)
    (label : LoopState → R) (resume : R) (hr : ∀ q, target (label q) = rows ports label resume q)
    (base : Stacks K) (r : LoopReady hw H a tick rs rev 0 s) :
    StackRuns target 1 (label .test) (installStacks ports base s)
      (label (.finish finish.body.entry)) (installStacks ports base s) := by
  have h := StackStep.pop (s := installStacks ports base s) (k := ports .marks) (hr .test)
  simp only [installStacks_at hp, r.marks, List.replicate_zero, List.head?_nil,
    List.tail_nil, Option.elim_none, installStacks_update hp] at h
  have he : s .marks = [] := r.marks
  rw [← he, Function.update_eq_self] at h
  exact .cons h (.nil ..)

omit [DecidableEq K] in
/-- The embedded word guess begins in the supplied width template and empty old-word stack. -/
theorem guessInput (ports : Port → K) (hp : Function.Injective ports) (base : Stacks K)
    (r : LoopReady hw H a tick rs rev q s) :
    installStacks (ports ∘ guessPorts) (installStacks ports base s)
      (TeamGuessWord.bank (List.replicate w true) [] []) = installStacks ports base s := by
  apply installStacks_eq (hp.comp guessPorts_injective)
  intro j
  cases j <;> simp [installStacks_at hp, guessPorts, TeamGuessWord.bank,
    r.width, r.saved, r.step.before]

/-- Each word guess changes only the old-word operand of the ambient bank. -/
theorem guessOutput (ports : Port → K) (hp : Function.Injective ports) (base : Stacks K)
    (r : LoopReady hw H a tick rs rev q s) (bits : List Bool) :
    installStacks (ports ∘ guessPorts) (installStacks ports base s)
      (TeamGuessWord.bank (List.replicate w true) [] bits) =
    installStacks ports base (Function.update s (word .before) bits) := by
  have e : Function.update (TeamGuessWord.bank (List.replicate w true) [] []) .out bits =
      TeamGuessWord.bank (List.replicate w true) [] bits := by funext j; cases j <;> rfl
  rw [← e, ← installStacks_update (hp.comp guessPorts_injective), guessInput ports hp base r,
    ← installStacks_update hp]
  rfl

/-- Deterministically emit the just-guessed word and prepare the next iteration. -/
theorem afterGuess (target : StackCode K R) (ports : Port → K) (hp : Function.Injective ports)
    (label : LoopState → R) (resume : R) (hr : ∀ q, target (label q) = rows ports label resume q)
    (base : Stacks K) (r : LoopReady hw H a tick rs rev q s) (old : Word w) (free : rs.length+2 ≤ 4*H) :
    ∃ n u, n ≤ 200*w+230 ∧
      StackRuns target n (guessLabel label .done) (installStacks ports base (Function.update s (word .before) (wordBits old)))
        (label .test) (installStacks ports base u) ∧
      LoopReady hw H (next a) (next tick) (rs++pair a tick old) ((wordBits old).reverse++rev) q u := by
  obtain ⟨n,u,hn,run,step,hm,hwidth,hs,hi⟩ := TeamBurstProbeStep.runs r.step old free
  exact ⟨n,u,hn,emitRun target ports hp label resume hr base run,
    step, hm.trans r.marks, hwidth.trans r.width, hs.trans r.saved, hi.trans r.input⟩

/-- The final reversal clears its scratch space and preserves the complete probe prefix. -/
theorem finalized_ready (r : LoopReady hw H a tick rs rev 0 s) :
    Ready hw H a tick rs [] (finalized s rev) :=
  ⟨r.step.address,r.step.time,r.step.before,r.step.after,rfl,r.step.scratch,r.step.lifted,
    r.step.buffer,r.step.fields⟩

end TeamBurstProbe

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeHandoffCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeHandoff

open VPVNP RAMTape BurstRAM TapeWord

/-- Both remaining budgets suffice on the execution branch. -/
theorem decision_execute_iff (remaining global burst : ℕ) :
    decision remaining global burst = .execute ↔ 1+burst ≤ remaining ∧ 1+burst ≤ global := by
  unfold decision
  split_ifs <;> simp_all <;> omega

private theorem guardPorts_injective (global : Bool) : Function.Injective (guardPorts global) := by
  intro x y h
  cases global <;> cases x <;> cases y <;> simp_all [guardPorts]

private theorem guardScan {w : ℕ} (b : Bool) (l g q : Word w) :
    StackRuns guardCode (8*w+2) (.scan b (.left true)) (guardBank l g q)
      (guardLabel b (.done (decide ((if b then g.val else l.val) ≤ q.val)))) (guardBank l g q) := by
  have h := SuccessorCap.run_lift (guardPorts b) (guardPorts_injective b) (guardLabel b)
    (target := guardCode) (by intro u hu; cases u <;> first | rfl | simp [SuccessorCap.code] at hu)
    (guardBank l g q) (by cases b <;> simp [guardBank, guardPorts])
    (by rfl) (by rfl)
  cases b <;> simpa [guardLabel, guardBank, guardPorts, value_wordBits] using h

/-- The actual bit scans compute the pre-burst branch. Both scans leave the complete
bank unchanged, so a refused instruction hands off its original state. -/
theorem guard_run {w : ℕ} (l g q : Word w) :
    StackRuns guardCode (if l.val ≤ q.val then 8*w+2 else 2*(8*w+2)) (.scan false (.left true))
      (guardBank l g q) (.done (decision l.val g.val q.val)) (guardBank l g q) := by
  have h := guardScan false l g q
  by_cases hl : l.val ≤ q.val
  · simpa [guardLabel, hl, decision] using h
  · have h' : StackRuns guardCode (8*w+2) (.scan false (.left true)) (guardBank l g q)
        (.scan true (.left true)) (guardBank l g q) := by simpa [guardLabel, hl] using h
    simpa [guardLabel, decision, hl, two_mul] using h'.trans (guardScan true l g q)

open RAMTape.PublicExprMachine

/-- The word updates after a passing guard are mathematical (unwrapped) additions and
subtractions. The outer clock plus remaining global capacity is represented by a word. -/
theorem charge_run {w : ℕ} (l g elapsed q : Word w)
    (pass : decision l.val g.val q.val = .execute)
    (persist : Word w) (log : BurstRAM.PrivateRAM.WriteLog w) :
    ∃ T ≤ 600*(w+1)^2, chargeCode.Runs T
      (ISA.bank Fin.elim0 persist (chargeRegisters l g elapsed q) log)
      (ISA.bank Fin.elim0 persist
        ![packed w (l.val-(1+q.val)), packed w (g.val-(1+q.val)), packed w (elapsed.val+(1+q.val)),
          q, (1 : Word w), packed w (1+q.val)] log) := by
  obtain ⟨hl, hg⟩ := (decision_execute_iff ..).mp pass
  have hcharge : 1+q.val < 2^w := hl.trans_lt l.isLt
  have hunit : (1 : Word w).val = 1 := by
    change 1 % (2^w) = 1
    exact Nat.mod_eq_of_lt (by omega)
  let reg := chargeRegisters l g elapsed q
  let c := packed w (1+q.val)
  have hc : c.val = 1+q.val := packed_val hcharge
  let r₁ := Function.update reg 5 c
  let r₂ := Function.update r₁ 0 (packed w (l.val-(1+q.val)))
  let r₃ := Function.update r₂ 1 (packed w (g.val-(1+q.val)))
  let r₄ := Function.update r₃ 2 (packed w (elapsed.val+(1+q.val)))
  obtain ⟨t₁, h₁, s₁⟩ := Arithmetic.runs Arithmetic.add 5 3 4 Fin.elim0 persist reg log
  have ha : (Arithmetic.add.eval (reg 3).val (reg 4).val) = 1+q.val := by
    change q.val + (1 : Word w).val = _; rw [hunit, Nat.add_comm]
  rw [ha] at s₁
  obtain ⟨t₂, h₂, s₂⟩ := Arithmetic.runs Arithmetic.sub 0 0 5 Fin.elim0 persist r₁ log
  have hb : Arithmetic.sub.eval (r₁ 0).val (r₁ 5).val = l.val - (1+q.val) := by
    simp [r₁, Arithmetic.eval, hc, reg, chargeRegisters]
  rw [hb] at s₂
  obtain ⟨t₃, h₃, s₃⟩ := Arithmetic.runs Arithmetic.sub 1 1 5 Fin.elim0 persist r₂ log
  have hd : Arithmetic.sub.eval (r₂ 1).val (r₂ 5).val = g.val - (1+q.val) := by
    simp [r₂, r₁, Arithmetic.eval, hc, reg, chargeRegisters]
  rw [hd] at s₃
  obtain ⟨t₄, h₄, s₄⟩ := Arithmetic.runs Arithmetic.add 2 2 5 Fin.elim0 persist r₃ log
  have he : Arithmetic.add.eval (r₃ 2).val (r₃ 5).val = elapsed.val + (1+q.val) := by
    simp [r₃, r₂, r₁, Arithmetic.eval, hc, reg, chargeRegisters]
  rw [he] at s₄
  have hfinal : r₄ = ![packed w (l.val-(1+q.val)), packed w (g.val-(1+q.val)),
        packed w (elapsed.val+(1+q.val)), q, (1 : Word w), c] := by
    funext j; fin_cases j <;> rfl
  refine ⟨t₁+t₂+t₃+t₄, by omega, ?_⟩
  rw [← hfinal]
  exact ((s₁.followedBy s₂).followedBy s₃).followedBy s₄

/-- No information is lost in the three updated counter words. -/
theorem charge_values {w : ℕ} (l g elapsed q : Word w)
    (pass : decision l.val g.val q.val = .execute) (safe : elapsed.val+g.val < 2^w) :
    (packed w (l.val-(1+q.val))).val = l.val-(1+q.val) ∧
      (packed w (g.val-(1+q.val))).val = g.val-(1+q.val) ∧
      (packed w (elapsed.val+(1+q.val))).val = elapsed.val+(1+q.val) := by
  obtain ⟨_, hg⟩ := (decision_execute_iff ..).mp pass
  exact ⟨packed_val ((Nat.sub_le ..).trans_lt l.isLt), packed_val ((Nat.sub_le ..).trans_lt g.isLt),
    packed_val (by omega)⟩

end TeamTapeHandoff

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeHandoffStep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeHandoff

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine

private theorem stepPorts_injective : Function.Injective stepPorts := by
  intro a b h
  cases a <;> cases b <;> first | rfl | contradiction

/-- Local capacity is tested first. Exactly the execute branch commits new counters,
and the saved data outside these six clock registers are preserved in every case. -/
theorem step_run {w : ℕ} (l g elapsed q : Word w) (persist : Word w) (log : PrivateRAM.WriteLog w) :
    ∃ T ≤ 2*(8*w+2) + 600*(w+1)^2, StackRuns stepCode T (.guard (.scan false (.left true)))
      (ISA.bank Fin.elim0 persist (chargeRegisters l g elapsed q) log) (.done (decision l.val g.val q.val))
      (ISA.bank Fin.elim0 persist (if decision l.val g.val q.val = .execute then chargedRegisters l g elapsed q
        else chargeRegisters l g elapsed q) log) := by
  let s := ISA.bank Fin.elim0 persist (chargeRegisters l g elapsed q) log
  let cost := if l.val ≤ q.val then 8*w+2 else 2*(8*w+2)
  have hb : cost ≤ 2*(8*w+2) := by dsimp [cost]; split <;> omega
  have hguard := (guard_run l g q).lift stepPorts stepPorts_injective dispatch s (target := stepCode) (by
    intro u h
    cases u with
    | scan => rfl
    | done d => simp [guardCode] at h)
  have hi : installStacks stepPorts s (guardBank l g q) = s :=
    installStacks_eq stepPorts_injective _ _ (by intro p; cases p <;> rfl)
  rw [hi] at hguard
  cases hdec : decision l.val g.val q.val with
  | handoff =>
    exact ⟨cost, hb.trans (Nat.le_add_right ..), by simpa only [hdec, dispatch, reduceCtorEq,
      ↓reduceIte] using hguard⟩
  | reject =>
    exact ⟨cost, hb.trans (Nat.le_add_right ..), by simpa only [hdec, dispatch, reduceCtorEq,
      ↓reduceIte] using hguard⟩
  | execute =>
    obtain ⟨t, ht, hcharge⟩ := charge_run l g elapsed q hdec persist log
    let label (u : Option chargeCode.State) : StepState := u.elim (.done .execute) StepState.charge
    have hc := hcharge.lift id Function.injective_id label s (target := stepCode) (by
      intro u hu; cases u with | none => contradiction | some _ => rfl)
    have hid (b : Stacks (ISA.Port 6 0)) : installStacks id s b = b :=
      funext fun p => installStacks_at Function.injective_id s b p
    rw [hid, hid] at hc
    rw [hdec] at hguard
    exact ⟨cost+t, Nat.add_le_add hb ht, by simpa only [label, dispatch, Option.elim_none,
      Option.elim_some, ↓reduceIte, cost, s, chargedRegisters] using hguard.trans hc⟩

end TeamTapeHandoff

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.LiveHeaderBits
section

namespace OAI
namespace Computability
namespace VPVNP

namespace LiveHeader

open BurstRAM BurstRAM.PrivateRAM
open scoped Fin.CommRing

variable {w : ℕ}

theorem testBit_wordBits (x : Word w) (i : Fin w) :
    x.val.testBit i.val = RAMSerialization.wordBits w x i := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  change decide (x.val / 2 ^ i.val % 2 = 1) = (finFunctionFinEquiv.symm x i == 1)
  rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, Fin.ext_iff, finFunctionFinEquiv_symm_apply_val]
  rfl

end LiveHeader

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamLocalClockPC
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClockPC

open VPVNP RAMTape BurstRAM TeamTapeHandoff

variable {w p k : ℕ}

private theorem extend_clip (p n : ℕ) (b : Bool) :
    extend b (clip p n) = clip p (2 * n + b.toNat) := by
  by_cases h : n < p
  · simp [clip, h, extend]
  · have h' : ¬ 2 * n + b.toNat < p := by omega
    simp [clip, h, h', extend]

private theorem update_stacks (tag pc tmp bits : List Bool) (port : Port) :
    Function.update (pcBank tag pc tmp) port bits = match port with
      | .tag => pcBank bits pc tmp
      | .pc => pcBank tag bits tmp
      | .tmp => pcBank tag pc bits := by
  funext j
  cases port <;> cases j <;> rfl

private theorem reverse_run (p : ℕ) (tag pc tmp : List Bool) :
    StackRuns (code p) (2 * pc.length + 1) .reverse (pcBank tag pc tmp)
      (.read (clip p 0)) (pcBank tag [] (pc.reverse ++ tmp)) := by
  induction pc generalizing tmp with
  | nil =>
    simp only [List.length_nil, List.reverse_nil, List.nil_append, Nat.mul_zero, Nat.zero_add]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [pcBank, List.head?_nil, List.head?_cons, List.tail_cons, List.tail_nil, update_stacks, Option.elim_none, Option.elim_some])
    exact .nil ..
  | cons b xs ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [pcBank, List.head?_nil, List.head?_cons, List.tail_cons, List.tail_nil, update_stacks, Option.elim_none, Option.elim_some])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [pcBank, List.head?_nil, List.head?_cons, List.tail_cons, List.tail_nil, update_stacks, Option.elim_none, Option.elim_some])
    exact ih (b :: tmp)

private theorem fold_digits (xs : List Bool) :
    xs.reverse.foldl digit 0 = TapeWord.value xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simp [List.reverse_cons, List.foldl_append, ih, digit, TapeWord.value, Nat.add_comm]

private theorem restore_run (p : ℕ) (tag pc tmp : List Bool) (acc : ℕ) :
    StackRuns (code p) (2 * tmp.length + 1) (.read (clip p acc)) (pcBank tag pc tmp)
      (.done (lookup p (tmp.foldl digit acc))) (pcBank tag (tmp.reverse ++ pc) []) := by
  induction tmp generalizing pc acc with
  | nil =>
    simp only [List.length_nil, List.reverse_nil, List.nil_append, Nat.mul_zero, Nat.zero_add]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [pcBank, List.head?_nil, List.head?_cons, List.tail_cons, List.tail_nil, update_stacks, Option.elim_none, Option.elim_some])
    exact .nil ..
  | cons b xs ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.foldl_cons]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [pcBank, List.head?_nil, List.head?_cons, List.tail_cons, List.tail_nil, update_stacks, Option.elim_none, Option.elim_some])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [pcBank, List.head?_nil, List.head?_cons, List.tail_cons, List.tail_nil, update_stacks, Option.elim_none, Option.elim_some])
    rw [extend_clip]
    exact ih (b :: pc) (digit acc b)

private theorem status_run (p : ℕ) (b : Bool) (tag pc tmp : List Bool) :
    StackRuns (code p) 2 .status (pcBank (b :: tag) pc tmp)
      (if b then .done .accepted else .reverse) (pcBank (b :: tag) pc tmp) := by
  ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [pcBank, List.head?_nil, List.head?_cons, List.tail_cons, List.tail_nil, update_stacks, Option.elim_none, Option.elim_some])
  ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [pcBank, List.head?_nil, List.head?_cons, List.tail_cons, List.tail_nil, update_stacks, Option.elim_none, Option.elim_some])
  exact .nil ..

private theorem stack_eta (s : Stacks Port) : pcBank (s .tag) (s .pc) (s .tmp) = s := by
  funext i
  cases i <;> rfl

/-- On a live tag, decode any PC bit list and restore all three stacks exactly.
The same running time covers out-of-range PC values and an empty program. -/
theorem live_run (p : ℕ) (s : Stacks Port) (tail : List Bool)
    (tag : s .tag = false :: tail) (scratch : s .tmp = []) :
    StackRuns (code p) (4 * (s .pc).length + 4) .status s
      (.done (lookup p (TapeWord.value (s .pc)))) s := by
  have start := status_run p false tail (s .pc) []
  have scan := reverse_run p (false :: tail) (s .pc) []
  have restore := restore_run p (false :: tail) [] (s .pc).reverse 0
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil, fold_digits] at restore
  rw [List.append_nil] at scan
  have he : pcBank (false :: tail) (s .pc) [] = s := by rw [← tag, ← scratch, stack_eta]
  rw [he] at start scan restore
  rw [show 4 * (s .pc).length + 4 =
    (2 + (2 * (s .pc).length + 1)) + (2 * (s .pc).length + 1) by omega]
  exact (start.trans scan).trans restore

end TeamLocalClockPC

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamOpcodeSelect
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamOpcodeSelect

open VPVNP BurstRAM RAMTape

variable {r k w a : ℕ}

private theorem routine_lookup (a n : ℕ) : routine (TeamLocalClockPC.lookup a n) = select a n := by
  let clipped := select a n
  change routine (match clipped with | none => .reject | some j => .live j) = clipped
  cases clipped <;> rfl

theorem ports_injective (idReg : Fin r) : Function.Injective (ports (k := k) idReg) := by
  intro i j h; cases i <;> cases j <;> simp_all [ports, show (14 : Fin 16) ≠ 15 by decide, show (15 : Fin 16) ≠ 14 by decide]

/-- The real finite selector takes four stack operations per bit and six fixed
operations. An empty library and a zero-width word obey the same bound. The
original contents of the tag scratch and every architectural port are restored. -/
theorem run (a : ℕ) (idReg : Fin r) (bank : Stacks (ISA.Port r k)) (idWord : Word w)
    (register : bank (.reg idReg) = wordBits idWord) (scratch : bank (.work 15) = []) :
    StackRuns (code a idReg) (4*w+6) .enter bank (.done (select a idWord.val)) bank := by
  let s := Function.update bank (.work 14) (false :: bank (.work 14))
  have first : StackRuns (code a idReg) 1 .enter bank (.scan .status) s :=
    .cons (.push rfl) (.nil ..)
  have tag : s (ports idReg .tag) = false :: bank (.work 14) := Function.update_self ..
  have ne : (ISA.Port.work 15 : ISA.Port r k) ≠ .work 14 := fun he =>
    (by decide : (15 : Fin 16) ≠ 14) (ISA.Port.work.inj he)
  have tmp : s (ports idReg .tmp) = [] := (Function.update_of_ne ne ..).trans scratch
  have word : s (ports idReg .pc) = wordBits idWord :=
    (Function.update_of_ne (by simp : (ISA.Port.reg idReg : ISA.Port r k) ≠ .work 14) ..).trans register
  have inner := TeamLocalClockPC.live_run a (s ∘ ports idReg) (bank (.work 14)) tag tmp
  have lifted := inner.lift (ports idReg) (ports_injective idReg) State.scan s (target := code a idReg) (by
    intro q h
    cases q with
    | done out => cases out <;> contradiction
    | _ => rfl)
  rw [installStacks_eq (ports_injective idReg) s (s ∘ ports idReg) (fun _ => rfl)] at lifted
  simp only [Function.comp_apply,word,length_wordBits,TapeWord.value_wordBits] at lifted
  let out := TeamLocalClockPC.lookup a idWord.val
  have endStep := StackStep.pop (k := ISA.Port.work 14) (s := s)
    (f := fun _ => State.done (routine out)) (q := State.scan (.done out)) (code := code a idReg) rfl
  have done : Function.update s (.work 14) (s (.work 14)).tail = bank := by
    change Function.update s (.work 14) (s (ports idReg .tag)).tail = bank
    rw [tag,List.tail_cons,Function.update_idem,Function.update_eq_self]
  rw [done] at endStep
  have last : StackRuns (code a idReg) 1 (.scan (.done out)) s (.done (select a idWord.val)) bank := by
    rw [← routine_lookup]
    exact .cons endStep (.nil ..)
  simpa only [show 1+(4*w+4)+1 = 4*w+6 by omega] using (first.trans lifted).trans last

/-- The selector embedded at arbitrary caller labels returns the dynamic routine
identifier on the original ISA bank. The caller chooses the actions for both
an out-of-range index and a valid routine. -/
theorem run_linked {Z : Type} (a : ℕ) (idReg : Fin r) (bank : Stacks (ISA.Port r k))
    (idWord : Word w) (register : bank (.reg idReg) = wordBits idWord) (scratch : bank (.work 15) = [])
    (target : StackCode (ISA.Port r k) Z) (label : State a → Z)
    (rows : ∀ q, ((code (k := k) a idReg) q).returns = false →
      target (label q) = ((code a idReg) q).rename id label) :
    StackRuns target (4*w+6) (label .enter) bank (label (.done (select a idWord.val))) bank := by
  have h := (run a idReg bank idWord register scratch).lift id Function.injective_id label bank rows
  have eq : installStacks id bank bank = bank := funext (installStacks_at Function.injective_id bank bank)
  simpa only [eq] using h

end TeamOpcodeSelect

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeISADispatch
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM

variable {v w p r k : ℕ}

theorem resume_none_of_continuing (T : Template p r k) (q : State T) (h : (code T q).returns = false) :
    resume? T q = none := by
  rcases q with i | q | i | cb <;> first | rfl | contradiction

private theorem prepare_link (T : Template p r k) (i : Fin p) {t : ℕ} {s out : Stacks (Port r k)}
    (h : (prepare (T.code i)).Runs t s out) :
    StackRuns (code T) t (localState T i (prepare (T.code i)).body.entry) s (finishState T i) out := by
  let routine := prepare (T.code i)
  let labels (q : Option routine.State) : State T := q.elim (finishState T i) (localState T i)
  have hc (q : Option routine.State) (hn : (routine.body.standalone q).returns = false) :
      code T (labels q) = (routine.body.standalone q).rename id labels := by
    cases q with
    | none => contradiction
    | some q => rfl
  have hi (t : Stacks (Port r k)) : installStacks id s t = t := by
    funext j
    exact installStacks_at Function.injective_id s t j
  simpa only [labels, Option.elim_none, Option.elim_some, hi] using
    h.lift id Function.injective_id labels s hc

private theorem finish_step (T : Template p r k) (pc : Fin p) (pub : Fin k → Word w) (c : LogConfig w p r) :
    let i := T.code pc
    StackStep (code T) (finishState T pc) (preparedBank i pub c)
      (callback T (exitFor i ((jumpTest i c).getD false))) (configBank pub (post i pub c)) := by
  dsimp only
  cases h : T.code pc <;> try exact .goto (by simp [code, finishState, h, finishOp, jumpTest])
  all_goals
    let s := configBank pub c
    let b := (jumpTest (T.code pc) c).getD false
    have hs : s (.work 0) = [] := rfl
    have he : code T (finishState T pc) = .pop (.work 0)
        (fun flag => callback T (exitFor (T.code pc) (flag.getD false))) := by
      simp only [code, finishState, h, finishOp]
    have hh := StackStep.pop (s := Function.update s (.work 0) [b]) he
    have hu : Function.update s (.work 0) [] = s := by rw [← hs, Function.update_eq_self]
    simp only [Function.update_self, List.head?_cons, Option.getD_some, List.tail_cons,
      Function.update_idem, hu] at hh
    simpa only [s, b, h, preparedBank, post, jumpTest, Option.getD_some] using hh

/-- The outgoing bank and the typed callback are explicitly determined by the
instruction, independently of how the caller uses either one. -/
theorem dispatch_step (T : Template p r k) (pub : Fin k → Word w) (c : LogConfig w p r) :
    let i := T.code c.pc
    ∃ steps ≤ prepareBound w c.writes.length + 2,
      StackRuns (code T) steps (entry T c.pc) (configBank pub c)
        (callback T (exitFor i ((jumpTest i c).getD false))) (configBank pub (post i pub c)) := by
  dsimp only
  let i := T.code c.pc
  obtain ⟨t, ht, hprep⟩ := prepare_runs i pub c
  have hb : StackStep (code T) (entry T c.pc) (configBank pub c)
      (localState T c.pc (prepare i).body.entry) (configBank pub c) := .goto rfl
  have he := finish_step T c.pc pub c
  exact ⟨(t+1)+1, by omega, .cons hb ((prepare_link T c.pc hprep).trans (.cons he (.nil ..)))⟩

end RAMTape.ISA

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamLink
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLink

open VPVNP.RAMTape TeamPrivateFragment

variable {K L Q R : Type} [DecidableEq K] [DecidableEq L]

/-- A normal return from an installed finite routine enters the caller's continuation at
the same clock tick. Ports outside the embedding retain their contents. -/
theorem routine {rt : FiniteRoutine K} {t : ℕ} {s out : Stacks K} (run : rt.Runs t s out)
    (target : StackCode L R) (ports : K → L) (hp : Function.Injective ports) (label : rt.State → R)
    (resume : R) (base : Stacks L)
    (rows : ∀ q, target (label q) = (rt.body.code q).rename ports (fun next => next.elim resume label)) :
    StackRuns target t (label rt.body.entry) (installStacks ports base s) resume (installStacks ports base out) := by
  have h := run.lift ports hp (fun q => q.elim resume label) base (by
    rintro (_ | q) hc
    · contradiction
    · exact rows q)
  exact h

/-- Link a same-port routine without changing its stack representation. -/
theorem routine_id {rt : FiniteRoutine K} {t : ℕ} {s out : Stacks K} (run : rt.Runs t s out)
    (target : StackCode K R) (label : rt.State → R) (resume : R)
    (rows : ∀ q, target (label q) = (rt.body.code q).rename id (fun next => next.elim resume label)) :
    StackRuns target t (label rt.body.entry) s resume out := by
  have e (z : Stacks K) : installStacks id s z = z := funext fun i => installStacks_at Function.injective_id s z i
  simpa only [e] using routine run target id Function.injective_id label resume s rows

end TeamLink

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamOpcodeDispatch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamOpcode.Dispatch

open VPVNP.RAMTape VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {p r k m w : ℕ}

private theorem install_id {K : Type*} (base small : Stacks K) : installStacks id base small = small := by
  funext i; exact installStacks_at Function.injective_id ..

private theorem native_run (P : Program p r k m) (pub : Fin k → Word w) (s : State w p r) :
    let i := P.base.code s.pc
    let cb := ISA.exitFor i ((ISA.jumpTest i s.logged).getD false)
    ∃ t ≤ 100*(w+1)^2 + 3, StackRuns (rows P) t (.isa (ISA.entry P.base s.pc))
      (ISA.configBank pub s.logged) (.exit (.native cb)) (ISA.configBank pub (ISA.post i pub s.logged)) := by
  intro i cb
  obtain ⟨t, ht, run⟩ := ISA.dispatch_step P.base pub s.logged
  have hc (q) (h : (ISA.code P.base q).returns = false) :
      rows P (.isa q) = (ISA.code P.base q).rename id Label.isa := by
    simp only [rows, ISA.resume_none_of_continuing _ _ h]
  have lifted := run.lift id Function.injective_id Label.isa (ISA.configBank pub s.logged) hc
  simp only [install_id] at lifted
  let b := ISA.configBank pub (ISA.post i pub s.logged)
  have last : StackRuns (rows P) 1 (.isa (ISA.callback P.base cb)) b (.exit (.native cb)) b :=
    .cons (.goto (by simp [rows])) (.nil ..)
  change t ≤ 100*(w+1)^2*(0+1)+2 at ht
  exact ⟨t+1, by omega, lifted.trans last⟩

private theorem preflight_run (P : Program p r k m) (pub : Fin k → Word w) (s : State w p r) (y : Fin r) :
    let z := s.reg y
    let endLabel : Label P := if z ≠ 0 then .isa (ISA.entry P.base s.pc) else .exit (.native .reject)
    StackRuns (rows P) (4*w+3) (.preflight s.pc y (.read false false)) (ISA.configBank pub s.logged)
      endLabel (ISA.configBank pub s.logged) := by
  intro z endLabel
  let bank := ISA.configBank pub s.logged
  let scanner := SuccessorEnds.code (ISA.Port.reg y : ISA.Port r k) (.work 15)
  have hc (q) (h : (scanner q).returns = false) :
      rows P (.preflight s.pc y q) = (scanner q).rename id (Label.preflight s.pc y) := by
    cases q <;> first | rfl | contradiction
  have hr := SuccessorEnds.word_run (ISA.Port.reg y) (.work 15) (by intro h; cases h) bank z rfl rfl
  have lift := hr.lift id Function.injective_id (Label.preflight s.pc y) bank hc
  simp only [install_id] at lift
  have hz : decide (0 < z.val) = decide (z ≠ 0) := by simp [Fin.pos_iff_ne_zero]
  have tail : StackRuns (rows P) 1 (.preflight s.pc y (.done (decide (z.val+1 < 2^w)) (decide (0<z.val))))
      bank endLabel bank := by
    refine .cons (.goto ?_) (.nil ..)
    simp only [rows, hz, decide_eq_true_eq, endLabel]
  exact lift.trans tail

/-- The actual named-stack table produces the native instruction's signed/probe/call exit
and the correct post-instruction register bank in a quadratic number of elementary steps. -/
theorem step (P : Program p r k m) (pub : Fin k → Word w) (s : State w p r) :
    let prepared := prepare P pub s
    ∃ t ≤ 110*(w+1)^2, StackRuns (rows P) t (.enter s.pc) (ISA.configBank pub s.logged)
      (.exit prepared.1) (ISA.configBank pub prepared.2) := by
  intro result
  have spare : 4*w + 7 ≤ 10*(w+1)^2 := by nlinarith [Nat.zero_le (w*w)]
  have cap : 1 ≤ 110*(w+1)^2 := by nlinarith
  cases tag : P.tag s.pc with
  | sign b pc =>
    simp only [result, prepare, tag]
    exact ⟨1, cap, .cons (.goto (by simp [rows, tag])) (.nil ..)⟩
  | call j a l pc =>
    simp only [result, prepare, tag]
    exact ⟨1, cap, .cons (.goto (by simp [rows, tag])) (.nil ..)⟩
  | callReg idReg addr len pc =>
    let bank := ISA.configBank pub s.logged
    let j := TeamOpcodeSelect.select m (s.reg idReg).val
    have run := TeamOpcodeSelect.run_linked m idReg bank (s.reg idReg) rfl rfl
      (rows P) (Label.select idReg addr len pc) (by
        intro q hc; cases q <;> first | rfl | simp [TeamOpcodeSelect.code] at hc)
    have first : StackRuns (rows P) 1 (.enter s.pc) bank (.select idReg addr len pc .enter) bank :=
      .cons (.goto (by simp [rows,tag])) (.nil ..)
    have last : StackRuns (rows P) 1 (.select idReg addr len pc (.done j)) bank (.exit (selectedExit j addr len pc)) bank :=
      .cons (.goto rfl) (.nil ..)
    exact ⟨1+(4*w+6)+1,by nlinarith [Nat.zero_le (w*w)],by simpa only [result,prepare,tag] using (first.trans run).trans last⟩
  | native =>
    let i := P.base.code s.pc
    by_cases allow : permitted i = true
    · cases hd : divisor i with
      | none =>
        have hg : enabled i s = true := by simp [enabled, allow, hd]
        obtain ⟨t, ht, run⟩ := native_run P pub s
        refine ⟨t+1, by nlinarith, .cons (.goto (q' := .isa (ISA.entry P.base s.pc)) ?_) ?_⟩
        · simp only [rows, tag, ← show i = P.base.code s.pc from rfl, allow, ↓reduceIte, hd]
        · simpa only [result, prepare, tag, ← show i = P.base.code s.pc from rfl, hg, ↓reduceIte] using run
      | some y =>
        have pre := preflight_run P pub s y
        dsimp only at pre
        have hg : enabled i s = decide (s.reg y ≠ 0) := by simp [enabled, allow, hd]
        by_cases nz : s.reg y ≠ 0
        · obtain ⟨t, ht, run⟩ := native_run P pub s
          refine ⟨(4*w+3+t)+1, by nlinarith, .cons (.goto (q' := .preflight s.pc y (.read false false)) ?_) ?_⟩
          · simp only [rows, tag, ← show i = P.base.code s.pc from rfl, allow, ↓reduceIte, hd]
          · rw [ite_eq_left nz] at pre
            have valid : enabled i s = true := hg.trans (decide_eq_true nz)
            simpa only [result, prepare, tag, ← show i = P.base.code s.pc from rfl, valid, ↓reduceIte] using pre.trans run
        · refine ⟨4*w+3+1, by nlinarith, .cons (.goto (q' := .preflight s.pc y (.read false false)) ?_) ?_⟩
          · simp only [rows, tag, ← show i = P.base.code s.pc from rfl, allow, ↓reduceIte, hd]
          · simpa only [result, prepare, tag, ← show i = P.base.code s.pc from rfl, hg, nz, decide_false,
              Bool.false_eq_true, ↓reduceIte] using pre
    · have dis : permitted i = false := Bool.eq_false_iff.mpr allow
      have hg : enabled i s = false := by simp [enabled, dis]
      refine ⟨1, cap, .cons (.goto (q' := .exit (.native .reject)) ?_) ?_⟩
      · simp only [rows, tag]; change (if permitted i then _ else _) = _; simp [dis]
      · simp only [result, prepare, tag, ← show i = P.base.code s.pc from rfl, hg, Bool.false_eq_true, ↓reduceIte]
        exact .nil ..

end TeamOpcode.Dispatch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamMemoryCallback
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamMemoryCallback

open VPVNP RAMTape BurstRAM RAMSerialization TeamPrivateFragment TeamProbeEmit

variable {r k w H : ℕ}

private theorem pre_runs {hw : 2 ≤ w+1} {pub : Fin k → Word w} {reg : Fin r → Word w} {t : Word w}
    {rs : List (WordRecord (w+1))} {s : Stacks (Port r k)} (op : Op r) (ready : Ready hw H pub reg t rs s) :
    ∃ n ≤ 13*w+7, (pre op).Runs n s (begun s op) := by
  let mid := Function.update s (word .address) (s (isa (.reg op.addr)))
  let next := Function.update mid (word .tick) (s tick)
  have h1 := TeamWords.assign_runs (isa (.reg op.addr)) (word .address) temp (by simp) (by simp)
    (by simp) s ready.tmp
  have h2 := TeamWords.assign_runs tick (word .tick) temp (by simp) (by simp) (by simp) mid
    (by simpa [mid] using ready.tmp)
  have h3 := SliceArithmetic.CallClear.clear_runs (word .before) next
  have hreg : s (isa (.reg op.addr)) = BurstRAM.wordBits (reg op.addr) := congrFun ready.registers _
  simp only [mid, Function.update_of_ne (show tick ≠ (word .address : Port r k) by simp)] at h2
  refine ⟨_, ?_, (h1.followedBy h2).followedBy h3⟩
  have ha := ready.short .address; have ht := ready.short .tick; have hb := ready.short .before
  simp [mid, next, hreg, ready.time]; omega

private theorem emit_inj : Function.Injective (emit : TeamProbeEmit.Port → Port r k) :=
  Sum.inr_injective.comp Sum.inl_injective

private theorem post_runs {hw : 2 ≤ w+1} {pub : Fin k → Word w} {reg : Fin r → Word w} {t : Word w}
    {rs : List (WordRecord (w+1))} {s : Stacks (Port r k)} (op : Op r) (old : Word w)
    (ready : Ready hw H pub reg t rs s) (free : rs.length+2 ≤ 4*H) :
    ∃ n out, n ≤ 167*w+215 ∧ (post op).Runs n (guessed s op old) out ∧
      Ready hw H pub (registers op reg old) t (rs++pair op reg t old) out := by
  let g := guessed s op old
  let z := operands op reg t old
  let staged := Function.update g (word .after) (g (src op))
  have hgReg (i) : g (isa (.reg i)) = BurstRAM.wordBits (reg i) := by
    exact congrFun ready.registers _
  have hsrc : g (src op) = BurstRAM.wordBits (z .after) := by
    cases op with
    | load d a => simp [g, guessed, src, z, operands]
    | store a i => exact hgReg i
  have tmpG : g temp = [] := ready.tmp
  have prepare := TeamWords.assign_runs (src op) (word .after) temp (by cases op <;> simp [src])
    (by cases op <;> simp [src]) (by simp) g tmpG
  have regStage : staged ∘ isa = ISA.bank pub 0 reg [] := ready.registers
  have hs : Staged hw H z rs (staged ∘ emit) := by
    refine ⟨?_,ready.scratch,ready.lifted,ready.buffer,ready.fields⟩
    intro i
    cases i with
    | address => exact congrFun ready.registers _
    | tick => exact ready.time
    | before => simp [staged, g, guessed, operands, z, emit, word]
    | after => simpa [staged, emit, word] using hsrc
  obtain ⟨em, small, he, emitRun, hend⟩ := TeamProbeEmit.runs hs free
  let v := installStacks emit staged small
  have hv : v ∘ emit = small := funext fun p => installStacks_at emit_inj staged small p
  have outside (p : ISA.Port r k) : v (isa p) = staged (isa p) := installStacks_outside _ _ (by simp [emit, isa])
  have outsideAux (p : Bool) : v (.inr (.inr p)) = staged (.inr (.inr p)) := installStacks_outside _ _ (by simp [emit])
  have rt := TeamProbeEmit.program.runs_onPorts emit_inj staged emitRun
  rw [installStacks_eq emit_inj staged (staged ∘ emit) (fun _ => rfl)] at rt
  have vregs : v ∘ isa = ISA.bank pub 0 reg [] := (funext outside).trans regStage
  have postV : Ready hw H pub reg t (rs++pair op reg t old) v := by
    rw [← hv] at hend
    exact ⟨vregs,(outsideAux false).trans ready.time,(outsideAux true).trans ready.tmp,
      fun i => by rw [show v (word i) = BurstRAM.wordBits (z i) from hend.operands i, length_wordBits],
      hend.scratch,hend.work,hend.buffer,hend.fields⟩
  have hl := ready.short .after
  have hlen : (g (word .after)).length ≤ w := hl
  have before : v (word .before) = BurstRAM.wordBits old := (congrFun hv _).trans (hend.operands .before)
  cases op with
  | store a i =>
    refine ⟨_,v,?_,(prepare.followedBy rt).followedBy (Routine.runs_ret v),postV⟩
    rw [hsrc, length_wordBits]; omega
  | load dst a =>
    let final := Function.update v (isa (.reg dst)) (BurstRAM.wordBits old)
    have update := TeamWords.assign_runs (word .before) (isa (.reg dst)) temp (by simp) (by simp) (by simp) v postV.tmp
    rw [before] at update
    have dval : v (isa (.reg dst)) = BurstRAM.wordBits (reg dst) := congrFun vregs _
    refine ⟨_,final,?_,(prepare.followedBy rt).followedBy update,?_,postV.time,postV.tmp,postV.short,
      postV.scratch,postV.lifted,postV.buffer,postV.fields⟩
    · rw [dval, hsrc, length_wordBits, length_wordBits, length_wordBits]; omega
    · rw [registers, ← ISA.bank_updateReg]
      funext p; by_cases eq : p = .reg dst <;> simp [final, eq, isa, ← vregs]

private theorem guess_inj : Function.Injective (guessPort (r := r) (k := k)) := by
  intro p q eq; cases p <;> cases q <;> simp_all [guessPort]

/-- The real stack machine takes exactly one spelling of the previous word, appends both
physical records, preserves the continuation bits and commits the advertised registers.
The bound includes every instruction of staging, guessing, emission and register writeback. -/
theorem run {hw : 2 ≤ w+1} {pub : Fin k → Word w} {reg : Fin r → Word w} {t : Word w}
    {rs : List (WordRecord (w+1))} {s : Stacks (Port r k)} (op : Op r) (old : Word w) (suffix : List Bool)
    (ready : Ready hw H pub reg t rs s) (free : rs.length+2 ≤ 4*H) :
    ∃ n out, n ≤ 186*w+225 ∧ StackRuns (replay (code op)) n (entry op, (BurstRAM.wordBits old).reverse ++ suffix) s
      (.done,suffix) out ∧ Ready hw H pub (registers op reg old) t (rs++pair op reg t old) out := by
  obtain ⟨a, ha, preRun⟩ := pre_runs op ready
  have hpre := TeamLink.routine_id preRun (code op) Label.setup (.guess .scan) (fun _ => rfl)
  let mid := begun s op
  let bits := BurstRAM.wordBits (reg op.addr)
  have hreg : s (isa (.reg op.addr)) = bits := congrFun ready.registers _
  have hinit : installStacks guessPort mid (TeamGuessWord.bank bits [] []) = mid := by
    apply installStacks_eq guess_inj
    intro p
    cases p <;> simp [mid, begun, guessPort, TeamGuessWord.bank, ready.tmp, hreg]
  have hout : installStacks guessPort mid (TeamGuessWord.bank bits [] (BurstRAM.wordBits old)) = guessed s op old := by
    apply installStacks_frame guess_inj
    · intro p; cases p <;> simp [guessed, begun, guessPort, TeamGuessWord.bank, ready.tmp, hreg]
    · intro p hp
      have ho := Ne.symm (hp .out)
      change p ≠ word .before at ho
      simp [guessed, ho, mid]
  have hguess := TeamGuessWord.replay_runs (code op) guessPort guess_inj Label.guess mid
    (fun q h => by cases q <;> first | rfl | contradiction) bits (BurstRAM.wordBits old) suffix
    (by simp [bits])
  rw [hinit, hout, show bits.length = w from length_wordBits _] at hguess
  have hg : StackRuns (replay (code op)) 1 (.guess .done, suffix) (guessed s op old)
      (.finish (post op).body.entry, suffix) (guessed s op old) := .cons (.goto rfl) (.nil ..)
  obtain ⟨b,out,hb,postRun,houtReady⟩ := post_runs op old ready free
  have hpost := TeamLink.routine_id postRun (code op) Label.finish .done (fun _ => rfl)
  refine ⟨_,out,?_,(((replay_segment hpre _).trans hguess).trans hg).trans (replay_segment hpost suffix),houtReady⟩
  omega

end TeamMemoryCallback

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamLocalClock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClock

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff

variable {w p r k m : ℕ}

/-- Copying the length register into the meter takes a linear number of bit instructions
and preserves the actual program state at a handoff. -/
theorem assign_runs (src dst : Port r k) (hd : src ≠ dst) (hs : src ≠ .copyScratch)
    (ht : dst ≠ .copyScratch) (s : Stacks (Port r k)) (hc : s .copyScratch = []) :
    (assign src dst).Runs ((s dst).length+1+(5*(s src).length+2)) s (Function.update s dst (s src)) := by
  have clear := SliceArithmetic.CallClear.clear_runs dst s
  have copy := SuccessorFields.prependCopy_runs src dst Port.copyScratch hd hs ht
    (Function.update s dst []) (by simp [Function.update_of_ne ht.symm, hc])
  simp only [Function.update_of_ne hd, Function.update_self, List.append_nil, Function.update_idem] at copy
  exact clear.followedBy copy

private theorem banks_update (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r)
    (reg : Fin 6 → Word w) (max : Word w) (stamp : List Bool) (dst : Fin 6) (x : Word w) :
    Function.update (banks pub s reg max stamp) (.meter (.reg dst)) (wordBits x) =
      banks pub s (Function.update reg dst x) max stamp := by
  funext u
  cases u with
  | meter v =>
    cases v with
    | reg j => by_cases h : j = dst <;> simp [banks, ISA.bank, h]
    | pub j => exact Fin.elim0 j
    | persistent | work | logPort => simp [banks, ISA.bank]
  | isa | stamp | copyScratch | maxBurst => simp [banks]

/-- Physical staging from an existing RAM register, including when its word is zero. -/
theorem stageLength_runs (pub : Fin k → Word w) (s : TeamOpcode.State w p r)
    (H left elapsed max : Word w) (j : Fin r) :
    (stageLength (k := k) j).Runs (6*w+3) (bank pub s H left elapsed max)
      (banks pub s.logged (chargeRegisters H left elapsed (s.reg j)) max []) := by
  have h := assign_runs (Port.isa (.reg j)) (.meter (.reg 3)) (by simp) (by simp) (by simp)
    (bank pub s H left elapsed max) rfl
  have he : Function.update (chargeRegisters H left elapsed 0) 3 (s.reg j) =
      chargeRegisters H left elapsed (s.reg j) := by funext a; fin_cases a <;> rfl
  change (stageLength j).Runs ((wordBits (0 : Word w)).length+1+(5*(wordBits (s.reg j)).length+2))
    _ (Function.update (banks pub s.logged (chargeRegisters H left elapsed 0) max [])
      (.meter (.reg 3)) (wordBits (s.reg j))) at h
  rwa [length_wordBits, length_wordBits, show w+1+(5*w+2)=6*w+3 by omega, banks_update, he] at h

/-- Replace only the meter bank after a word-kernel operation. -/
theorem install_meter (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r) (reg reg' : Fin 6 → Word w)
    (max : Word w) (stamp : List Bool) :
    installStacks Port.meter (banks pub s reg max stamp) (ISA.bank Fin.elim0 0 reg' []) =
      banks pub s reg' max stamp := by
  funext u
  cases u with
  | meter v => exact installStacks_at (fun _ _ h => Port.meter.inj h) _ _ _
  | isa | stamp | copyScratch | maxBurst => rw [installStacks_outside (hl := fun _ => by simp)]; rfl

/-- Replace only the architecture bank after dispatching an opcode. -/
theorem install_isa (pub : Fin k → Word w) (s s' : PrivateRAM.LogConfig w p r)
    (reg : Fin 6 → Word w) (max : Word w) (stamp : List Bool) :
    installStacks Port.isa (banks pub s reg max stamp) (ISA.configBank pub s') =
      banks pub s' reg max stamp := by
  funext u
  cases u with
  | isa v => exact installStacks_at (fun _ _ h => Port.isa.inj h) _ _ _
  | meter | stamp | copyScratch | maxBurst => rw [installStacks_outside (hl := fun _ => by simp)]; rfl

/-- Install a meter operation without disturbing any saved probe or architectural operand. -/
theorem meter_runs {a : FiniteRoutine (ISA.Port 6 0)} {t : ℕ} (pub : Fin k → Word w)
    (s : PrivateRAM.LogConfig w p r) (reg reg' : Fin 6 → Word w) (max : Word w) (stamp : List Bool)
    (h : a.Runs t (ISA.bank Fin.elim0 0 reg []) (ISA.bank Fin.elim0 0 reg' [])) :
    (a.onPorts Port.meter).Runs t (banks pub s reg max stamp) (banks pub s reg' max stamp) := by
  simpa only [install_meter] using a.runs_onPorts (fun _ _ h => Port.meter.inj h) (banks pub s reg max stamp) h

/-- Clearing the staging registers restores the entry invariant while preserving the stamp. -/
theorem clearMeter_runs (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r)
    (H left elapsed q scratch max : Word w) (stamp : List Bool) :
    clearMeter.Runs (2*(8*w+3)) (banks pub s ![H,left,elapsed,q,1,scratch] max stamp)
      (banks pub s (chargeRegisters H left elapsed 0) max stamp) := by
  let reg := ![H,left,elapsed,q,(1 : Word w),scratch]
  let r' := Function.update reg (3 : Fin 6) (0 : Word w)
  have first := ISA.loadLiteral_run 0 3 Fin.elim0 (0 : Word w) reg []
  have second := ISA.loadLiteral_run 0 5 Fin.elim0 (0 : Word w) r' []
  have he : Function.update r' 5 (Fin.ofNat (2^w) 0) = chargeRegisters H left elapsed 0 := by
    funext j; fin_cases j <;> rfl
  rw [he] at second
  exact meter_runs pub s reg _ max stamp (by simpa only [two_mul] using first.followedBy second)

/-- The first probe timestamp is saved separately, even when the private call reads zero
words. Transient meter words are cleared before the callback takes control. -/
theorem finishCharge_runs (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r)
    (H left elapsed q max : Word w) (pass : decision H.val left.val q.val = .execute)
    (safe : elapsed.val+left.val < 2^w) :
    ∃ T ≤ 150*(w+1)^2 + 5*w+2 + 2*(8*w+3), finishCharge.Runs T
      (banks pub s (chargedRegisters H left elapsed q) max [])
      (banks pub s (chargeRegisters (packed w (H.val-(1+q.val))) (packed w (left.val-(1+q.val)))
        (packed w (elapsed.val+(1+q.val))) 0) max (wordBits (packed w (elapsed.val+1)))) := by
  let reg := chargedRegisters H left elapsed q
  let firstTick := packed w (elapsed.val+1)
  let r' := Function.update reg (5 : Fin 6) firstTick
  obtain ⟨t, ht, hr⟩ := Arithmetic.runs Arithmetic.sub (5 : Fin 6) 2 3 Fin.elim0 (0 : Word w) reg []
  obtain ⟨_, _, htime⟩ := charge_values H left elapsed q pass safe
  have hv : Arithmetic.sub.eval (reg 2).val (reg 3).val = elapsed.val+1 := by
    change (packed w (elapsed.val+(1+q.val))).val - q.val = elapsed.val+1
    rw [htime]; omega
  rw [hv] at hr
  have first := meter_runs pub s reg r' max [] hr
  let b := banks pub s r' max []
  have second := SuccessorFields.prependCopy_runs (Port.meter (.reg 5)) Port.stamp Port.copyScratch
    (by simp) (by simp) (by simp) b rfl
  have hst : Function.update b Port.stamp (wordBits firstTick ++ []) =
      banks pub s r' max (wordBits firstTick) := by
    funext u; cases u <;> simp [banks, b]
  change (SuccessorFields.prependCopy (.meter (.reg 5)) Port.stamp Port.copyScratch).Runs
    (5*(wordBits firstTick).length+2) b (Function.update b Port.stamp (wordBits firstTick ++ [])) at second
  rw [hst, length_wordBits] at second
  let h' := packed w (H.val-(1+q.val))
  let g' := packed w (left.val-(1+q.val))
  let e' := packed w (elapsed.val+(1+q.val))
  have he : r' = ![h',g',e',q,(1 : Word w),firstTick] := by funext j; fin_cases j <;> rfl
  have last := clearMeter_runs pub s h' g' e' q firstTick max (wordBits firstTick)
  rw [← he] at last
  exact ⟨t+(5*w+2)+2*(8*w+3), by omega, (first.followedBy second).followedBy last⟩

end TeamLocalClock

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamLocalClockLoop
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClock.Loop

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff

variable {w p r k m : ℕ}

private theorem sizePorts_inj (len : Fin r) : Function.Injective (sizePorts (k := k) len) := by
  intro u v he
  cases u <;> cases v <;> simp_all [sizePorts]

private theorem installRoutine {K Z : Type} [DecidableEq K] (routine : FiniteRoutine K) (C : StackCode K Z)
    (label : routine.State → Z) (exit : Z) (hc : ∀ q, C (label q) = (routine.body.code q).rename id
      (fun u => u.elim exit label)) {t : ℕ} {s b : Stacks K} (run : routine.Runs t s b) :
    StackRuns C t (label routine.body.entry) s exit b := by
  have h := run.lift id Function.injective_id (fun u => u.elim exit label) s (target := C) (by
    rintro (_ | q) hr
    · contradiction
    · exact hc q)
  have hi (v : Stacks K) : installStacks id s v = v := funext fun j => installStacks_at Function.injective_id s v j
  simpa only [hi, Option.elim_some, Option.elim_none] using h

/-- The literal word limit on a private read is checked against the actual live register
before entering the staging or metering code. -/
theorem size_run (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (s : TeamOpcode.State w p r)
    (H left elapsed max : Word w) (len : Fin r) :
    StackRuns (rows P) (8*w+2) (.size s.pc len (.left true)) (bank pub s H left elapsed max)
      (if s.reg len ≤ max then .stage s.pc len (stageLength len).body.entry else .exit .reject)
      (bank pub s H left elapsed max) := by
  have h := SuccessorCap.run_lift (sizePorts len) (sizePorts_inj len) (sizeLabel s.pc len)
    (target := rows P) (by intro u hu; cases u <;> first | rfl | simp [SuccessorCap.code] at hu)
    (bank pub s H left elapsed max)
    (show (wordBits (s.reg len)).length = (wordBits max).length by simp) rfl rfl
  change StackRuns (rows P) (8*(wordBits (s.reg len)).length+2) _ _
    (sizeLabel s.pc len (.done (decide (TapeWord.value (wordBits (s.reg len)) ≤ TapeWord.value (wordBits max))))) _ at h
  simpa only [length_wordBits, TapeWord.value_wordBits, sizeLabel, decide_eq_true_eq, Fin.le_def] using h

private theorem stage_run (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (s : TeamOpcode.State w p r)
    (H left elapsed max : Word w) (len : Fin r) :
    StackRuns (rows P) (6*w+3) (.stage s.pc len (stageLength len).body.entry) (bank pub s H left elapsed max)
      (.check s.pc (.guard (.scan false (.left true))))
      (banks pub s.logged (chargeRegisters H left elapsed (s.reg len)) max []) :=
  installRoutine (stageLength (k := k) len) (rows P) (Label.stage s.pc len) _ (fun _ => rfl) (stageLength_runs ..)

private theorem check_run (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (s : TeamOpcode.State w p r)
    (H left elapsed q max : Word w) :
    ∃ t ≤ 2*(8*w+2)+600*(w+1)^2, StackRuns (rows P) t (.check s.pc (.guard (.scan false (.left true))))
      (banks pub s.logged (chargeRegisters H left elapsed q) max [])
      (checkLabel s.pc (.done (decision H.val left.val q.val)))
      (banks pub s.logged (if decision H.val left.val q.val = .execute then chargedRegisters H left elapsed q
        else chargeRegisters H left elapsed q) max []) := by
  obtain ⟨t, ht, hr⟩ := step_run H left elapsed q 0 []
  have h := hr.lift Port.meter (fun _ _ he => Port.meter.inj he) (checkLabel s.pc)
    (banks pub s.logged (chargeRegisters H left elapsed q) max []) (target := rows P) (by
      intro z hz; cases z with
      | guard | charge => rfl
      | done d => simp [stepCode] at hz)
  exact ⟨t, ht, by simpa only [install_meter, checkLabel] using h⟩

private theorem opcode_run (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (s : TeamOpcode.State w p r)
    (reg : Fin 6 → Word w) (max : Word w) (stamp : List Bool) :
    ∃ t ≤ 110*(w+1)^2, StackRuns (rows P) t (.opcode (.enter s.pc)) (banks pub s.logged reg max stamp)
      (.exit (.callback (TeamOpcode.prepare P pub s).1)) (banks pub (TeamOpcode.prepare P pub s).2 reg max stamp) := by
  obtain ⟨t, ht, run⟩ := TeamOpcode.Dispatch.step P pub s
  have h := run.lift Port.isa (fun _ _ he => Port.isa.inj he) opcodeLabel (banks pub s.logged reg max stamp)
    (target := rows P) (by intro q hq; cases q <;> first | rfl | simp [TeamOpcode.Dispatch.rows] at hq)
  exact ⟨t, ht, by simpa only [install_isa, opcodeLabel] using h⟩

private theorem after_guard_run (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (H left elapsed q max : Word w) (safe : elapsed.val+left.val < 2^w) :
    ∃ t ≤ 1000*(w+1)^2, StackRuns (rows P) t (.check s.pc (.guard (.scan false (.left true))))
      (banks pub s.logged (chargeRegisters H left elapsed q) max []) (.exit (afterGuard P pub s H left elapsed q max).1)
      (afterGuard P pub s H left elapsed q max).2 := by
  obtain ⟨t, ht, hcheck⟩ := check_run P pub s H left elapsed q max
  cases hd : decision H.val left.val q.val with
  | handoff =>
    have hc := installRoutine clearMeter (rows P) (.clear (.handoff s.pc)) _ (fun _ => rfl)
      (clearMeter_runs pub s.logged H left elapsed q 0 max [])
    simp only [hd, checkLabel, reduceCtorEq, ↓reduceIte] at hcheck
    exact ⟨t+2*(8*w+3), by nlinarith [Nat.zero_le (w*w)], by simpa only [afterGuard, hd, bank] using hcheck.trans hc⟩
  | reject =>
    have hc := installRoutine clearMeter (rows P) (.clear .reject) _ (fun _ => rfl)
      (clearMeter_runs pub s.logged H left elapsed q 0 max [])
    simp only [hd, checkLabel, reduceCtorEq, ↓reduceIte] at hcheck
    exact ⟨t+2*(8*w+3), by nlinarith [Nat.zero_le (w*w)], by simpa only [afterGuard, hd, bank] using hcheck.trans hc⟩
  | execute =>
    obtain ⟨tf, hf, finish⟩ := finishCharge_runs pub s.logged H left elapsed q max hd safe
    have hfinish := installRoutine finishCharge (rows P) (.finish s.pc) _ (fun _ => rfl) finish
    obtain ⟨top, ho, hop⟩ := opcode_run P pub s _ max (wordBits (packed w (elapsed.val+1)))
    simp only [hd, checkLabel, ↓reduceIte] at hcheck
    exact ⟨t+tf+top, by nlinarith [Nat.zero_le (w*w)], by simpa only [afterGuard, hd] using (hcheck.trans hfinish).trans hop⟩

/-- One concrete fixed table guards the whole instruction, stamps its first probe tick
and dispatches it on the actual `ISA.configBank`. Local refusal, over-budget rejection,
and native halt all return their prescribed architecture without executing the opcode. -/
theorem step (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (s : TeamOpcode.State w p r)
    (H left elapsed max : Word w) (safe : elapsed.val + left.val < 2^w) :
    ∃ t ≤ 1050*(w+1)^2, StackRuns (rows P) t (.enter s.pc) (bank pub s H left elapsed max)
      (.exit (result P pub s H left elapsed max).1) (result P pub s H left elapsed max).2 := by
  cases hk : kind P s.pc with
  | accept | reject =>
    exact ⟨1, by nlinarith [Nat.zero_le (w*w)], by simp only [result, hk]; exact .cons (.goto (by simp [rows, hk])) (.nil ..)⟩
  | ordinary =>
    obtain ⟨t, ht, hrun⟩ := after_guard_run P pub s H left elapsed 0 max safe
    simp only [result, hk]
    exact ⟨t+1, by nlinarith [Nat.zero_le (w*w)], .cons (.goto (by simp [rows, hk])) hrun⟩
  | burst len =>
    have hs := size_run P pub s H left elapsed max len
    by_cases hb : s.reg len ≤ max
    · rw [ite_eq_left hb] at hs
      obtain ⟨t, ht, run⟩ := after_guard_run P pub s H left elapsed (s.reg len) max safe
      have all := (hs.trans (stage_run P pub s H left elapsed max len)).trans run
      simp only [result, hk, hb, ↓reduceIte]
      exact ⟨8*w+2+(6*w+3)+t+1, by nlinarith [Nat.zero_le (w*w)], .cons (.goto (by simp [rows, hk])) all⟩
    · rw [ite_eq_right hb] at hs
      simp only [result, hk, hb, ↓reduceIte]
      exact ⟨8*w+2+1, by nlinarith [Nat.zero_le (w*w)], .cons (.goto (by simp [rows, hk])) hs⟩

end TeamLocalClock.Loop

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamBurstProbeGeometry
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstProbe

open VPVNP BurstRAM RAMSerialization
open TeamBurstProbeStep (next)
variable {w : ℕ}

/-- The low-bit-first physical private argument has the encoding read by the native call. -/
theorem bytes_eq_inputBits (vs : List (Word w)) : bytes vs = TeamPrivateCall.inputBits vs := by
  simp only [bytes, TeamPrivateCall.inputBits, LiveHeader.testBit_wordBits]
  rfl

/-- Decoding every physical slot yields precisely the canonical widened pair expansion
of the paper's read records, even when the last read is at the greatest word address. -/
theorem records_decode (a t : Word w) (vs : List (Word w))
    (ha : a.val+vs.length ≤ 2^w) (ht : t.val+vs.length ≤ 2^w) :
    (records a t vs).map WordRecord.record =
      ((claimed a.val t.val vs).map TeamProbeEmit.widenRecord).flatMap TeamRecords.pair := by
  induction vs generalizing a t with
  | nil => rfl
  | cons v vs ih =>
    have first : (TeamBurstProbeStep.pair a t v).map WordRecord.record =
        TeamRecords.pair (TeamProbeEmit.widenRecord ⟨a.val,t.val,v,v⟩) := rfl
    simp only [records, List.map_append, claimed, List.map_cons, List.flatMap_cons, first]
    congr 1
    by_cases e : vs = []
    · subst vs; rfl
    have pos := List.length_pos_iff.mpr e
    simp only [List.length_cons] at ha ht
    have a' : (next a).val = a.val+1 := Nat.mod_eq_of_lt (by omega)
    have t' : (next t).val = t.val+1 := Nat.mod_eq_of_lt (by omega)
    have rest := ih (next a) (next t) (by rw [a']; omega) (by rw [t']; omega)
    simpa only [a',t'] using rest

end TeamBurstProbe

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamEventRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamEventRecords

open VPVNP RAMSerialization TeamRAM
open BurstRAM (Word Memory)
variable {w : ℕ}

/-- The logical burst fields are exactly the ones encoded by the physical iterator. -/
theorem burst_fields (a t : ℕ) (vs : List (Word w)) (bs : List Bool) (sg : Sign) :
    eventFields t ⟨.burst a vs.length,vs,bs,sg⟩ = TeamBurstProbe.claimed a t vs := by
  induction vs generalizing a t with
  | nil => rfl
  | cons v vs ih => exact congrArg (⟨a,t,v,v⟩ :: ·) (ih (a+1) (t+1))

/-- Both real sorting slots produced by the physical ordinary load/store implement its
logical event, including the checked previous word on an overwrite. -/
theorem ordinary_decode {r : ℕ} (op : TeamMemoryCallback.Op r) (reg : Fin r → Word w)
    (t old : Word w) (bs : List Bool) (sg : Sign) :
    let act : TeamTranscript.Action (Word w) := .ordinary (some ((reg op.addr).val,
      match op with | .load .. => none | .store _ src => some (reg src)))
    ((TeamMemoryCallback.pair op reg t old).map WordRecord.record) =
      ((eventFields t.val ⟨act,[old],bs,sg⟩).map TeamProbeEmit.widenRecord).flatMap TeamRecords.pair := by
  cases op <;> rfl

/-- The physical consecutive-read slots and the ordinary slots use precisely the same
reconstruction from event fields, with the common widened sorter representation. -/
theorem burst_decode (a t : Word w) (vs : List (Word w)) (bs : List Bool) (sg : Sign)
    (ha : a.val+vs.length ≤ 2^w) (ht : t.val+vs.length ≤ 2^w) :
    (TeamBurstProbe.records a t vs).map WordRecord.record =
      ((eventFields t.val ⟨.burst a.val vs.length,vs,bs,sg⟩).map TeamProbeEmit.widenRecord).flatMap TeamRecords.pair := by
  rw [burst_fields]
  exact TeamBurstProbe.records_decode _ _ _ ha ht

/-- The staged ordinary callback appends exactly these typed words. -/
theorem ordinary_slots {r : ℕ} (op : TeamMemoryCallback.Op r) (reg : Fin r → Word w)
    (t old : Word w) (bs : List Bool) (sg : Sign) :
    let act : TeamTranscript.Action (Word w) := .ordinary (some ((reg op.addr).val,
      match op with | .load .. => none | .store _ src => some (reg src)))
    TeamMemoryCallback.pair op reg t old = physicalSlots t.val ⟨act,[old],bs,sg⟩ :=
  (physicalSlots_of_decode _ _ _ (ordinary_decode ..)).symm

/-- The mounted private-input loop appends the corresponding typed consecutive rows. -/
theorem burst_slots (a t : Word w) (vs : List (Word w)) (bs : List Bool) (sg : Sign)
    (ha : a.val+vs.length ≤ 2^w) (ht : t.val+vs.length ≤ 2^w) :
    TeamBurstProbe.records a t vs = physicalSlots t.val ⟨.burst a.val vs.length,vs,bs,sg⟩ :=
  (physicalSlots_of_decode _ _ _ (burst_decode a t vs bs sg ha ht)).symm

end TeamEventRecords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamBurstCallbackSetup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstCallbackSetup

open VPVNP BurstRAM RAMTape

variable {r w H : ℕ}

/-- The entry submachine has distinct physical ports after mounting it in the callback. -/
theorem entryPorts_injective : Function.Injective (entryPorts (r := r)) := by
  intro i j h
  cases i <;> cases j <;> first
    | (rename_i p q; cases p <;> cases q <;> simp_all [entryPorts])
    | (rename_i p; cases p <;> simp_all [entryPorts])
    | simp_all [entryPorts]

variable {hw : 2 ≤ w+1} {a q tick cap : Word w}
variable {rs : List (RAMSerialization.WordRecord (w+1))} {s : Stacks (Port r)}

/-- The physical setup cost is independent of the requested length and the public cap. -/
theorem runs (addr len : Fin r) (h : Ready hw H addr len a q tick cap rs s) :
    ∃ n ≤ 60*(w+1), (program addr len).Runs n s (prepared addr len s) := by
  let clean := SliceArithmetic.CallClear.erased overwritten s
  obtain ⟨t,ht,clear⟩ := SliceArithmetic.CallClear.cleanup_runs overwritten s w h.short
  let copy (i j : Port r) (u : Stacks (Port r)) := Function.update u j (u i)
  let x := copy (.reg addr) (word .address) clean
  let y := copy (.reg len) (.guard .length) x
  let z := copy .stamp (word .tick) y
  have c1 := SuccessorFields.prependCopy_runs (.reg addr) (word .address) tmp (by simp)
    (by simp) (by simp) clean (by rfl)
  have c2 := SuccessorFields.prependCopy_runs (.reg len) (.guard .length) tmp (by simp)
    (by simp) (by simp) x (by rfl)
  have c3 := SuccessorFields.prependCopy_runs (.stamp : Port r) (word .tick) tmp (by simp)
    (by simp) (by simp) y (by rfl)
  have c4 := WordCopy.mapWord_run tmp (.step .width) (fun _ => true)
    (src := (Port.stamp : Port r)) (by simp) (by simp) (by simp) z (by rfl)
  have c1' : (SuccessorFields.prependCopy (.reg addr) (word .address) tmp).Runs (5*w+2) clean x := by
    simpa only [show clean (word .address) = [] from rfl, List.append_nil,
      show (clean (.reg addr)).length = w from (congrArg List.length h.address).trans (length_wordBits a)] using c1
  have c2' : (SuccessorFields.prependCopy (.reg len) (.guard .length) tmp).Runs (5*w+2) x y := by
    simpa only [show x (.guard .length) = [] from rfl, List.append_nil,
      show (x (.reg len)).length = w from (congrArg List.length h.length).trans (length_wordBits q)] using c2
  have c3' : (SuccessorFields.prependCopy .stamp (word .tick) tmp).Runs (5*w+2) y z := by
    simpa only [show y (word .tick) = [] from rfl, List.append_nil,
      show (y .stamp).length = w from (congrArg List.length h.time).trans (length_wordBits tick)] using c3
  have eq : Function.update z (.step .width) (List.replicate (z .stamp).length true) =
      prepared addr len s := by
    funext i
    cases i with
    | reg | stamp | maxBurst | high => rfl
    | guard k => cases k <;> rfl
    | step k =>
      cases k with
      | probe p =>
        cases p with
        | operand i => cases i <;> rfl
        | lifted | buffer | temp => rfl
      | _ => rfl
  rw [List.map_const', List.reverse_replicate, show z (.step .width) = [] from rfl,
    List.append_nil, eq, show (z .stamp).length = w from (congrArg List.length h.time).trans (length_wordBits tick)] at c4
  change t ≤ 17*(w+1)+1 at ht
  exact ⟨_, by omega, (((clear.followedBy c1').followedBy c2').followedBy c3').followedBy c4⟩

/-- The finite entry guard sees the same address as the burst probe and a clean countdown. -/
theorem entry_ready {addr len : Fin r} (h : Ready hw H addr len a q tick cap rs s) :
    TeamBurstEntry.Ready a q cap (prepared addr len s ∘ entryPorts) :=
  ⟨⟨h.address,h.length,h.capWord,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

/-- Before the entry table installs the countdown, the loop is ready with zero markers. -/
theorem loop_ready {addr len : Fin r} (h : Ready hw H addr len a q tick cap rs s) :
    TeamBurstProbe.LoopReady hw H a tick rs [] 0 (prepared addr len s ∘ Port.step) :=
  ⟨⟨h.address,h.time,rfl,rfl,rfl,rfl,h.lifted,h.buffer,h.fields⟩,rfl,
    by change List.replicate (s .stamp).length true = _; rw [h.time, length_wordBits],rfl,rfl⟩

end TeamBurstCallbackSetup

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamBurstCallback
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstCallback

open VPVNP BurstRAM RAMTape RAMSerialization
open TeamBurstCallbackSetup (Port Ready)

/-- Framing a probe run in its callback and then in an enclosing machine agrees with
framing it directly in the enclosing machine. -/
theorem mount_step {r : ℕ} {K : Type} (ports : Port r → K) (hp : Function.Injective ports)
    (base : Stacks K) (s : Stacks (Port r)) (u : Stacks TeamBurstProbeStep.Port) :
    installStacks (ports ∘ Port.step) (installStacks ports base s) u =
      installStacks ports base (withStep s u) := by
  apply installStacks_frame (hp.comp (fun _ _ h => Port.step.inj h))
  · intro j
    exact installStacks_at hp base (withStep s u) (.step j)
  · intro k hk
    by_cases h : ∃ j, ports j = k
    · obtain ⟨j,rfl⟩ := h
      rw [installStacks_at hp, installStacks_at hp]
      cases j with
      | step j => exact (hk j rfl).elim
      | _ => rfl
    · rw [installStacks_outside _ _ (not_exists.mp h), installStacks_outside _ _ (not_exists.mp h)]

variable {r w H : ℕ} {hw : 2 ≤ w+1} {addr len : Fin r} {a q tick cap : Word w}
variable {rs : List (WordRecord (w+1))} {s : Stacks (Port r)}

/-- The setup and guard leave exactly the ready bank required by the installed loop. -/
theorem ready_loop (ready : Ready hw H addr len a q tick cap rs s) :
    TeamBurstProbe.LoopReady hw H a tick rs [] q.val ((initialized addr len s q.val) ∘ Port.step) := by
  have first := TeamBurstCallbackSetup.loop_ready ready
  refine ⟨⟨first.step.address, first.step.time, first.step.before, first.step.after, first.step.bytes,
    first.step.scratch, ?_, ?_, ?_⟩, ?_, first.width, first.saved, first.input⟩
  · exact first.step.lifted
  · exact first.step.buffer
  · exact first.step.fields
  · simp [initialized, Function.comp_apply]

variable {K R : Type} [DecidableEq K]

omit [DecidableEq K] in
/-- A guard bank is the restriction of the full callback bank to the guard's physical ports. -/
private theorem mount_eq (ports : Port r → K) (hp : Function.Injective ports) (base : Stacks K)
    (u : Stacks (Port r)) :
    installStacks (ports ∘ TeamBurstCallbackSetup.entryPorts) (installStacks ports base u)
      (u ∘ TeamBurstCallbackSetup.entryPorts) = installStacks ports base u :=
  installStacks_eq (hp.comp TeamBurstCallbackSetup.entryPorts_injective) _ _ fun _ =>
    installStacks_at hp ..

/-- The valid callback deterministically reaches the first probe test on the real bank.
The two source registers may alias. -/
theorem start_valid (target : StackCode K R) (ports : Port r → K) (hp : Function.Injective ports)
    (label : State addr len → R) (resume : R)
    (hr : ∀ z, target (label z) = rows addr len ports label resume z) (base : Stacks K)
    (ready : Ready hw H addr len a q tick cap rs s) (legal : q.val ≤ cap.val ∧ a.val+q.val ≤ 2^w) :
    ∃ n ≤ entryCost w q.val, StackRuns target n (label (start addr len)) (installStacks ports base s)
      (label (.loop .test)) (installStacks ports base (initialized addr len s q.val)) := by
  let u := TeamBurstCallbackSetup.prepared addr len s
  let m := TeamBurstCallbackSetup.entryPorts (r := r)
  obtain ⟨k,hk,rk⟩ := TeamBurstCallbackSetup.runs addr len ready
  have r₁ := TeamLink.routine rk target ports hp (label ∘ State.setup)
    (label (.entry TeamBurstEntry.program.body.entry)) base fun z => hr (.setup z)
  obtain ⟨j,hj,rj⟩ := TeamBurstEntry.runs (TeamBurstCallbackSetup.entry_ready ready) legal
  have inj := hp.comp (TeamBurstCallbackSetup.entryPorts_injective (r := r))
  have r₂ := TeamLink.routine rj target (ports ∘ m) inj (label ∘ State.entry) (label (.loop .test))
    (installStacks ports base u) fun z => hr (.entry z)
  have same := mount_eq ports hp base u
  change installStacks (ports ∘ m) (installStacks ports base u) (u ∘ m) = installStacks ports base u at same
  change StackRuns target j _ (installStacks (ports ∘ m) (installStacks ports base u) (u ∘ m)) _
    (installStacks (ports ∘ m) (installStacks ports base u) (TeamBurstEntry.prepared (u ∘ m) q.val)) at r₂
  rw [TeamBurstEntry.prepared, ← installStacks_update inj, same] at r₂
  change StackRuns target j _ (installStacks ports base u) _
    (Function.update (installStacks ports base u) (ports (.step .marks)) (List.replicate q.val true)) at r₂
  rw [installStacks_update hp] at r₂
  exact ⟨_, Nat.add_le_add hk hj, r₁.trans r₂⟩

/-- A failed guard reaches an actual rejecting row in the enclosing machine without
consuming a choice or entering the word-guess loop. -/
theorem start_invalid_label (target : StackCode K R) (ports : Port r → K) (hp : Function.Injective ports)
    (label : State addr len → R) (resume : R)
    (hr : ∀ z, target (label z) = rows addr len ports label resume z) (base : Stacks K)
    (ready : Ready hw H addr len a q tick cap rs s) (bad : ¬ (q.val ≤ cap.val ∧ a.val+q.val ≤ 2^w)) :
    ∃ n ≤ rejectCost w, ∃ bank, StackRuns target n (label (start addr len)) (installStacks ports base s)
      (label (.entry TeamBurstEntry.rejection)) bank ∧ target (label (.entry TeamBurstEntry.rejection)) = .halt false := by
  let u := TeamBurstCallbackSetup.prepared addr len s
  let m := TeamBurstCallbackSetup.entryPorts (r := r)
  let toState (z : Option TeamBurstEntry.program.State) : R :=
    z.elim (label (.loop .test)) (label ∘ State.entry)
  obtain ⟨k,hk,rk⟩ := TeamBurstCallbackSetup.runs addr len ready
  have r₁ := TeamLink.routine rk target ports hp (label ∘ State.setup)
    (label (.entry TeamBurstEntry.program.body.entry)) base fun z => hr (.setup z)
  have rj := TeamBurstEntry.invalid_runs (TeamBurstCallbackSetup.entry_ready ready) bad
  have r₂ := rj.lift (target := target) (ports ∘ m) (hp.comp TeamBurstCallbackSetup.entryPorts_injective)
    toState (installStacks ports base u) (by
      rintro (_ | z) h
      · contradiction
      · exact hr (.entry z))
  change StackRuns target (18*w+9) (label (.entry TeamBurstEntry.program.body.entry))
    (installStacks (ports ∘ m) (installStacks ports base u) (u ∘ m))
    (label (.entry TeamBurstEntry.rejection))
    (installStacks (ports ∘ m) (installStacks ports base u) (u ∘ m)) at r₂
  have same := mount_eq ports hp base u
  rw [same] at r₂
  refine ⟨_, Nat.add_le_add_right hk _, _, r₁.trans r₂, ?_⟩
  simpa only [rows, TeamBurstEntry.rejection_code, StackOp.rename] using hr (.entry TeamBurstEntry.rejection)

end TeamBurstCallback

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamBurstProbeReplay
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstProbe

open VPVNP RAMTape BurstRAM TeamPrivateFragment
open TeamBurstProbeStep (Port Ready next pair word)

private theorem loopTime_succ (w q k : ℕ) :
    loopTime w (q+1) k = 1+(6*w+2)+(200*w+230)+loopTime w q (w+k) := by
  unfold loopTime
  ring

/-- Replay each guess along the actual word-choice rows, emit its two physical records,
and deliver the chronological word bytes to the enclosing signed private call. -/
theorem replay_runs {K R : Type} [DecidableEq K] (target : StackCode K R)
    (ports : Port → K) (hp : Function.Injective ports) (label : LoopState → R)
    (resume : R) (hr : ∀ j, target (label j) = rows ports label resume j)
    (base : Stacks K) {w H : ℕ} {hw : 2 ≤ w+1} (vs : List (Word w))
    (a tick : Word w) (rs : List (RAMSerialization.WordRecord (w+1))) (rev suffix : List Bool)
    (s : Stacks Port) (ready : LoopReady hw H a tick rs rev vs.length s)
    (free : rs.length+2*vs.length ≤ 4*H) :
    ∃ t u, t ≤ loopTime w vs.length rev.length ∧
      StackRuns (replay target) t (label .test, choices vs++suffix) (installStacks ports base s)
        (resume,suffix) (installStacks ports base u) ∧
      Ready hw H (advance vs.length a) (advance vs.length tick) (rs++records a tick vs) [] u ∧
      u .privateInput = rev.reverse++bytes vs ∧ u .marks = [] ∧
      u .width = List.replicate w true ∧ u .saved = [] := by
  induction vs generalizing a tick rs rev s with
  | nil =>
    have first := emptyMark target ports hp label resume hr base ready
    have last := finishRun target ports hp label resume hr base s rev ready.step.bytes ready.input
    have run := replay_segment (first.trans last) suffix
    refine ⟨_,finalized s rev, ?_, run, ?_, ?_, ready.marks, ready.width, ready.saved⟩
    · simp [loopTime]; omega
    · simpa only [records,List.append_nil,List.length_nil,advance,Nat.rec_zero] using finalized_ready ready
    · simp [finalized,bytes]
  | cons v vs ih =>
    have pop := consumeMark target ports hp label resume hr base ready
    have marked := ready.pop
    let u := afterPop s vs.length
    have guess := TeamGuessWord.replay_runs target (ports ∘ guessPorts)
      (hp.comp guessPorts_injective) (guessLabel label) (installStacks ports base u)
      (guessRows target ports label resume hr) (List.replicate w true) (wordBits v)
      (choices vs++suffix) (by simp [length_wordBits])
    rw [guessInput ports hp base marked, guessOutput ports hp base marked] at guess
    simp only [List.length_replicate] at guess
    have freeStep : rs.length+2 ≤ 4*H := by simp only [List.length_cons,Nat.mul_add] at free; omega
    obtain ⟨n,s',hn,emit,nextReady⟩ := afterGuess target ports hp label resume hr base marked v freeStep
    have freeNext : (rs++pair a tick v).length+2*vs.length ≤ 4*H := by
      rw [List.length_append, show (pair a tick v).length = 2 from rfl]
      simp only [List.length_cons,Nat.mul_add] at free
      omega
    obtain ⟨n',out,hn',later,recordsReady,input,marks,width,saved⟩ :=
      ih (next a) (next tick) (rs++pair a tick v) ((wordBits v).reverse++rev) s' nextReady freeNext
    have run := (((replay_segment pop ((wordBits v).reverse++(choices vs++suffix))).trans guess).trans
      (replay_segment emit (choices vs++suffix))).trans later
    refine ⟨1+(6*w+2)+n+n',out,?_,?_,?_,?_,marks,width,saved⟩
    · rw [List.length_cons,loopTime_succ]
      simp only [List.length_append,List.length_reverse,length_wordBits] at hn'
      omega
    · simpa only [choices,List.flatMap_cons,List.append_assoc] using run
    · simpa only [List.length_cons,advance_succ,records,List.append_assoc] using recordsReady
    · simpa only [List.reverse_append,List.reverse_reverse,List.append_assoc,bytes,List.flatMap_cons] using input

end TeamBurstProbe

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamBurstCallbackReplay
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstCallback

open VPVNP BurstRAM RAMTape RAMSerialization TeamPrivateFragment
open TeamBurstCallbackSetup (Port Ready)

variable {r w H : ℕ} {hw : 2 ≤ w+1} {addr len : Fin r} {a q tick cap : Word w}
variable {rs : List (WordRecord (w+1))} {s : Stacks (Port r)}
variable {K R : Type} [DecidableEq K]

/-- A valid burst replays its chronological vector of guesses, preserves every architectural
register, appends its timed sorter records and fills the private input in low-bit-first order. -/
theorem replay_callback (target : StackCode K R) (ports : Port r → K) (hp : Function.Injective ports)
    (label : State addr len → R) (resume : R)
    (hr : ∀ z, target (label z) = rows addr len ports label resume z) (base : Stacks K)
    (ready : Ready hw H addr len a q tick cap rs s)
    (legal : q.val ≤ cap.val ∧ a.val+q.val ≤ 2^w) (free : rs.length+2*q.val ≤ 4*H)
    (vs : List (Word w)) (length : vs.length = q.val) (suffix : List Bool) :
    ∃ t out, t ≤ entryCost w q.val + TeamBurstProbe.loopTime w q.val 0 ∧
      StackRuns (replay target) t (label (start addr len), TeamBurstProbe.choices vs++suffix)
        (installStacks ports base s) (resume,suffix) (installStacks ports base out) ∧
      TeamBurstProbeStep.Ready hw H (TeamBurstProbe.advance q.val a) (TeamBurstProbe.advance q.val tick)
        (rs++TeamBurstProbe.records a tick vs) [] (out ∘ Port.step) ∧
      out (.step .privateInput) = TeamBurstProbe.bytes vs ∧ out (.step .marks) = [] ∧
      out (.step .width) = List.replicate w true ∧ out (.step .saved) = [] ∧
      (∀ i, out (.reg i) = s (.reg i)) ∧ out .stamp = s .stamp ∧ out .maxBurst = s .maxBurst ∧
      (∀ j, out (.guard j) = initialized addr len s q.val (.guard j)) ∧ out .high = [] := by
  let staged := initialized addr len s q.val
  let bank := installStacks ports base staged
  have inj : Function.Injective (ports ∘ Port.step) := hp.comp fun _ _ h => Port.step.inj h
  have mount : installStacks (ports ∘ Port.step) bank (staged ∘ Port.step) = bank :=
    installStacks_eq inj _ _ fun _ => installStacks_at hp ..
  obtain ⟨n,hn,prep⟩ := start_valid target ports hp label resume hr base ready legal
  have go := replay_segment prep (TeamBurstProbe.choices vs++suffix)
  have hloop : TeamBurstProbe.LoopReady hw H a tick rs [] vs.length (staged ∘ Port.step) := by
    rw [length]; exact ready_loop ready
  obtain ⟨k,u,hk,loop,stepReady,input,marks,width,saved⟩ := TeamBurstProbe.replay_runs
    target (ports ∘ Port.step) inj (label ∘ State.loop) resume (fun z => hr (.loop z)) bank
    vs a tick rs [] suffix (staged ∘ Port.step) hloop (by simpa [length] using free)
  rw [mount, mount_step ports hp base staged] at loop
  simp only [length, List.length_nil, List.reverse_nil, List.nil_append] at hk stepReady input
  exact ⟨_, withStep staged u, Nat.add_le_add hn hk, go.trans loop, stepReady, input, marks,
    width, saved, fun _ => rfl, rfl, rfl, fun _ => rfl, rfl⟩

end TeamBurstCallback

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteChoices
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteChoices

open TeamPrivateTape TeamPrivateFragment TeamPrivateValue

/-- Consecutive portions of one stream concatenate in the order used by the processor. -/
theorem prefix_add (s : Supply) (a b : ℕ) : takeBits s (a+b) = takeBits s a ++ takeBits (drop s a) b := by
  induction a generalizing s with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, prefix_succ, prefix_succ, ih]
    simp only [List.cons_append, drop_drop, Nat.one_add]

variable {Q : Type} {d : ℕ}

end TeamSiteChoices

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSitePorts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM

variable {r k m g d : ℕ}

/-- The ordinary callback's distinct named ports have distinct physical locations. -/
theorem memory_injective : Function.Injective (memory (r := r) (k := k) (d := d)) := by
  rintro (p | p | b) (q | q | c) h <;>
    first | cases b <;> cases c <;> simp_all [memory] | cases b <;> simp_all [memory] |
      cases c <;> simp_all [memory] | simp_all [memory]

/-- The loader and native machine use pairwise distinct physical ports. -/
theorem privateTape_injective : Function.Injective (privateTape (r := r) (k := k) (m := m) (g := g)) := by
  rintro (b | p) (c | q) h <;>
    first | cases b <;> cases c <;> simp_all [privateTape] | cases b <;> simp_all [privateTape] |
      cases c <;> simp_all [privateTape] | simp_all [privateTape]

end TeamSite

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSitePrivate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM TeamPrivateTape TeamPrivateFragment TeamSiteChoices

variable {Q Γ : Type} {m g w r k : ℕ}

/-- A signed RAM result uses exactly the bits on a bounded native path. -/
theorem Macro.eval_iff (M : Macro Q Γ m g) (fuel : ℕ) (vs : List (Word w)) (bits : List Bool)
    (result : TeamRAM.Sign) :
    M.eval fuel vs bits = some result ↔
      ∃ n < fuel, ∃ out u, Run (trackTable M.alphabet M.table) n M.start (M.initial vs) bits out u ∧
        TeamPrivateCall.sign out = result := by
  constructor
  · intro h
    obtain ⟨⟨out,u⟩, hn, hs⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨n,hf,run⟩ := TeamPrivateCall.evaluate_spec hn
    exact ⟨n,hf,out,u,run,hs⟩
  · rintro ⟨n, hf, out, u, run, h⟩
    simp [Macro.eval, TeamPrivateCall.evaluate_of_run run hf, h]

/-- Replaying the real call in the site bank consumes exactly its own native choices.
Only the private workspace is erased, so the outer program and the already emitted
probe records survive the return. -/
theorem Macro.run (M : Macro Q Γ m g) (vs : List (Word w)) {n choices out u}
    (h : Run (trackTable M.alphabet M.table) n M.start (M.initial vs) choices out u)
    (rest : List Bool) (base : Stacks (Port r k (m*g)))
    (ready : base ∘ privateTape = TeamPrivateInput.initial (TeamPrivateCall.inputBits vs)) :
    ∃ t ≤ (2*g+4)*(vs.length*w) + n*(3*(m*g)+2) + 2*(m*g)+5,
      StackRuns (replay M.rows) t (.load .start, choices++rest) base (.result out,rest)
        (installStacks privateTape base (fun _ => [])) := by
  let bs := TeamPrivateCall.inputBits vs
  have src := TeamPrivateCompiler.run_input M.alphabet M.digit M.inputTape M.table M.start bs h rest
  have time := TeamPrivateCompiler.run_input_cost_le M.alphabet M.digit M.inputTape M.table M.start bs h
  have lift := TeamLink.replay_lift src M.rows privateTape privateTape_injective id base (fun _ _ => rfl)
  have he := installStacks_eq privateTape_injective base (TeamPrivateInput.initial bs) (congrFun ready)
  rw [show bs.length = vs.length*w from TeamPrivateCall.inputBits_length vs] at time
  exact ⟨_,time, by simpa only [id_eq, he] using lift⟩

end TeamSite

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteLoop
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Loop

open VPVNP RAMTape BurstRAM TeamPrivateFragment TeamSiteChoices

variable {Q Γ : Type} {p r k a m g w : ℕ}

/-- The installed burst fragment preserves the distinct locations of all its operands. -/
theorem burstPort_injective {d : ℕ} : Function.Injective (burstPort (r := r) (k := k) (d := d)) := by
  intro i j h; cases i <;> cases j <;> simp_all [burstPort]

/-- The outer loop performs the complete guarded opcode preparation before consuming
any branch bit or modifying any record. -/
theorem clock_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (sg : Option Bool)
    (pub : Fin k → Word w) (s : TeamOpcode.State w p r) (block left elapsed max : Word w)
    (safe : elapsed.val+left.val < 2^w) (base : Stacks (Port r k (m*g)))
    (hc : base ∘ Port.clock = TeamLocalClock.bank pub s block left elapsed max) (bits : List Bool) :
    let x := TeamLocalClock.Loop.result P pub s block left elapsed max
    ∃ n ≤ 1050*(w+1)^2, StackRuns (replay (code P lib)) n (.clock sg (.enter s.pc),bits) base
      (.clock sg (.exit x.1),bits) (installStacks Port.clock base x.2) := by
  intro x
  obtain ⟨n,hn,run⟩ := TeamLocalClock.Loop.step P pub s block left elapsed max safe
  have lift := run.lift Port.clock (fun _ _ he => Port.clock.inj he) (Label.clock sg) base
    (target := code P lib) (by intro q h; cases q <;> first | rfl | simp [TeamLocalClock.Loop.rows] at h)
  have he := installStacks_eq (fun _ _ he => Port.clock.inj he) base
    (TeamLocalClock.bank pub s block left elapsed max) (congrFun hc)
  exact ⟨n,hn,by simpa only [he] using replay_segment lift bits⟩

/-- Every successful callback clears its timestamp in exactly one stack pop per
remaining bit plus the final empty pop. The continuation receives all suffix choices. -/
theorem reset_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (sg : Option Bool) (pc : Fin p) (s : Stacks (Port r k (m*g))) (bits : List Bool) :
    StackRuns (replay (code P lib)) ((s (.clock .stamp)).length+1) (resume sg pc,bits) s
      (.clock sg (.enter pc),bits) (Function.update s (.clock .stamp) []) :=
  replay_segment (TeamLink.routine_id (SliceArithmetic.CallClear.clear_runs _ s) (code P lib)
    (.reset sg pc) (.clock sg (.enter pc)) (fun _ => rfl)) bits

/-- Each binary RAM branch is realized by one literal binary row with the source's
false/true ordering, even when both branch PCs coincide. -/
theorem choose_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (sg : Option Bool) (yes no : Fin p) (b : Bool) (rest : List Bool) (s : Stacks (Port r k (m*g))) :
    StackRuns (replay (code P lib)) 1 (.clock sg (.exit (.callback (.native (.choose yes no)))),b::rest) s
      (resume sg (if b then yes else no),rest) s := by
  cases b <;> exact .cons (.goto rfl) (.nil ..)

end TeamSite.Loop

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteEvents
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteEvents

open VPVNP RAMTape BurstRAM TeamSiteChoices TeamPrivateTape

variable {Q Γ : Type} {w p r a m g d : ℕ}

theorem prefix_nil (s : Supply) : Prefix s [] := rfl

/-- Split the branch supply at the end of an encoded segment. -/
theorem prefix_append (s : Supply) (x y : List Bool) :
    Prefix s (x ++ y) ↔ Prefix s x ∧ Prefix (drop s x.length) y := by
  simp only [Prefix, List.length_append, prefix_add]
  exact ⟨fun h => List.append_inj h (prefix_length s _), fun ⟨hx,hy⟩ => congrArg₂ List.append hx hy⟩

/-- Each word occupies exactly its advertised width on the physical branch stream. -/
theorem choices_length (vs : List (Word w)) : (TeamBurstProbe.choices vs).length = vs.length*w := by
  induction vs with
  | nil => simp [TeamBurstProbe.choices]
  | cons v vs ih =>
    change ((wordBits v).reverse ++ TeamBurstProbe.choices vs).length = (vs.length+1)*w
    simp only [List.length_append, List.length_reverse, length_wordBits, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Reading words consumes exactly the physical guess prefix. -/
theorem readWords_prefix (s : Supply) (q : ℕ) : Prefix s (TeamBurstProbe.choices (readWords w q s)) := by
  induction q generalizing s with
  | zero => rfl
  | succ q ih =>
    rw [readWords, TeamBurstProbe.choices, List.flatMap_cons, prefix_append]
    constructor
    · simp only [Prefix, readWord_bits, prefix_length]
    · change Prefix (drop s (wordBits (readWord w s)).reverse.length) (TeamBurstProbe.choices _)
      simpa only [List.length_reverse, length_wordBits] using ih (drop s w)

/-- A well-sized list of claimed words is uniquely determined by its encoded prefix. -/
theorem readWords_eq (s : Supply) (vs : List (Word w)) (h : Prefix s (TeamBurstProbe.choices vs)) :
    readWords w vs.length s = vs := by
  induction vs generalizing s with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨head, tail⟩ := (prefix_append s (wordBits v).reverse (TeamBurstProbe.choices vs)).mp h
    have bits : (wordBits (readWord w s)).reverse = (wordBits v).reverse := by
      simpa only [readWord_bits, Prefix, List.length_reverse, length_wordBits] using head
    have eq : readWord w s = v := by
      apply Fin.ext
      simpa only [List.reverse_reverse, TapeWord.value_wordBits] using
        congrArg TapeWord.value (congrArg List.reverse bits)
    rw [List.length_cons, readWords, eq, ih (drop s w) (by simpa only [List.length_reverse, length_wordBits] using tail)]

/-- The supply evaluator follows exactly the finite native path, with no surplus
or missing choice allowed. This also covers rejecting private halts. -/
theorem readPrivate_iff (P : Table Q d) (fuel : ℕ) (q : Q) (t : Fin d → Track)
    (s : Supply) (bs : List Bool) (out : Option Bool) (u : Fin d → Track) :
    readPrivate P fuel q t s = some (bs,out,u) ↔
      TeamPrivateCall.evaluate P fuel q t bs = some (out,u) ∧ Prefix s bs := by
  induction fuel generalizing q t bs s with
  | zero => simp [readPrivate, TeamPrivateCall.evaluate]
  | succ fuel ih =>
    cases h : P q (heads t) with
    | halt acc neg =>
      cases bs <;> simp [readPrivate, TeamPrivateCall.evaluate, h, prefix_nil]
    | one c => simpa [readPrivate, TeamPrivateCall.evaluate, h] using ih c.next (c.apply t) s bs
    | two l r =>
      cases bs with
      | nil => simp [readPrivate, TeamPrivateCall.evaluate, h, Option.map_eq_some_iff]
      | cons b bs =>
        by_cases hb : s 0 = b
        · simp only [readPrivate, TeamPrivateCall.evaluate, h, hb, prefix_cons_iff, true_and]
          rw [Option.map_eq_some_iff]
          constructor
          · rintro ⟨⟨cs,z,v⟩, he, heq⟩
            obtain ⟨rfl,rfl,rfl⟩ : cs = bs ∧ z = out ∧ v = u := by simpa using heq
            exact (ih ..).mp he
          · intro he; exact ⟨(bs,out,u), (ih ..).mpr he, rfl⟩
        · simp [readPrivate, TeamPrivateCall.evaluate, h, hb, Option.map_eq_some_iff]

/-- The external action fixes the number of old words of every enabled transition. -/
theorem old_length {S : Type*} {i : TeamRAM.Instr w S} {act bs vs t sg}
    (action : i.action = some act) (adv : i.advance bs vs = some (t, sg)) :
    vs.length = probes act := by
  cases i with
  | accept | reject => contradiction
  | localStep | choose | load | store =>
    obtain rfl := Option.some.inj action
    rcases vs with _ | ⟨v, _ | ⟨u,vs⟩⟩ <;> rcases bs with _ | ⟨b, _ | ⟨c,bs⟩⟩ <;>
      first | rfl | contradiction
  | call addr q run next =>
    by_cases h : addr.val+q ≤ 2^w
    · obtain rfl : TeamTranscript.Action.burst addr.val q = act := by simpa [TeamRAM.Instr.action,h] using action
      by_contra hq
      change vs.length ≠ q at hq
      simp [TeamRAM.Instr.advance, hq] at adv
    · simp [TeamRAM.Instr.action,h] at action

private theorem private_branches_iff (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel : ℕ)
    (j : Fin a) (addr len : Fin r) (pc : Fin p) (vs : List (Word w)) (s : Supply) (bs : List Bool) :
    branches lib fuel (.call j addr len pc) vs s = some bs ↔
      (∃ sign, (lib j).eval fuel vs bs = some sign) ∧ Prefix s bs := by
  change ((readPrivate _ _ _ _ _).map Prod.fst = some _) ↔ _
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨cs,out,u⟩, hr, rfl⟩
    obtain ⟨he,hp⟩ := (readPrivate_iff ..).mp hr
    exact ⟨⟨TeamPrivateCall.sign out, by simp [TeamSite.Macro.eval,he]⟩,hp⟩
  · rintro ⟨⟨sign, he⟩, hp⟩
    obtain ⟨⟨out,u⟩,hr,_⟩ := Option.map_eq_some_iff.mp he
    exact ⟨(bs,out,u), (readPrivate_iff ..).mpr ⟨hr,hp⟩,rfl⟩

private theorem branches_prefix (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel : ℕ)
    (out : TeamOpcode.Exit p r a) (vs : List (Word w)) (s : Supply) (bs : List Bool)
    (h : branches lib fuel out vs s = some bs) : Prefix s bs := by
  cases out with
  | sign => obtain rfl := Option.some.inj h; rfl
  | call j addr len pc => exact ((private_branches_iff ..).mp h).2
  | native cb =>
    cases cb <;> obtain rfl := Option.some.inj h <;> rfl

private theorem branches_of_advance (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel : ℕ)
    (bank : PrivateRAM.LogConfig w p r) (out : TeamOpcode.Exit p r a) (vs : List (Word w))
    (s : Supply) (bs : List Bool) {t sg}
    (ha : (out.action (macros lib fuel) bank).advance bs vs = some (t,sg))
    (hp : Prefix s bs) : branches lib fuel out vs s = some bs := by
  cases out with
  | call j addr len pc =>
    apply (private_branches_iff ..).mpr
    change (if vs.length = _ then ((lib j).eval fuel vs bs).map _ else none) = some (t,sg) at ha
    split at ha
    · obtain ⟨z,he,_⟩ := Option.map_eq_some_iff.mp ha
      exact ⟨⟨z,he⟩,hp⟩
    · contradiction
  | sign =>
    cases bs <;> first | rfl | contradiction
  | native cb =>
    cases cb with
    | choose =>
      rcases bs with _ | ⟨b, _ | ⟨c,bs⟩⟩
      · contradiction
      · change some [s 0] = some [b]
        rw [(prefix_cons_iff ..).mp hp |>.1]
      · contradiction
    | next | read | write | accept | reject | returnState =>
      cases bs <;> first | rfl | contradiction

/-- A successful event follows the fetched transition and the exact physical choice
prefix. Conversely each event with those properties is the decoder's unique result. -/
theorem generate_iff (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel cap : ℕ)
    (bank : PrivateRAM.LogConfig w p r) (out : TeamOpcode.Exit p r a) (s : Supply) (z : Next w p r) :
    generate lib fuel cap bank out s = some z ↔
      (out.action (macros lib fuel) bank).action = some z.event.action ∧
      (out.action (macros lib fuel) bank).advance z.event.choices z.event.old = some (z.state,z.event.sign) ∧
      z.event.action.extra ≤ cap ∧ Prefix s z.bits := by
  constructor
  · intro hg
    simp only [generate, bind, Option.bind_eq_some_iff] at hg
    obtain ⟨act,ha,u,guardOk,bs,hb,⟨t,sg⟩,hn,hz⟩ := hg
    have hc : act.extra ≤ cap := by by_contra h; simp [h] at guardOk
    obtain rfl := Option.some.inj hz
    refine ⟨ha,hn,hc,(prefix_append ..).mpr ⟨readWords_prefix ..,?_⟩⟩
    simpa only [choices_length, readWords_length] using branches_prefix lib fuel out _ _ bs hb
  · rintro ⟨ha,hn,hc,hp⟩
    obtain ⟨hw,hb⟩ := (prefix_append ..).mp hp
    have hl := old_length ha hn
    have hv : readWords w (probes z.event.action) s = z.event.old := hl ▸ readWords_eq s z.event.old hw
    have hb' := branches_of_advance lib fuel bank out z.event.old
      (drop s (probes z.event.action * w)) z.event.choices hn (by simpa only [choices_length, hl] using hb)
    rcases z with ⟨⟨act,vs,bs,sg⟩,t⟩
    simp only at ha hn hc hv hb'
    simp [generate, ha, hc, hv, hb', hn]

end TeamSiteEvents

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteMeter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM TeamTapeHandoff RAMTape.PublicExprMachine

variable {w p r k a : ℕ}

/-- The first probe timestamp fits even for a burst using the last available ticks. -/
theorem Window.first_val (c : Window w) {q : ℕ} (safe : c.Safe) (fits : c.Fits q) :
    c.first.val = c.elapsed.val+1 := by
  obtain ⟨_,hg⟩ := fits
  change c.elapsed.val+c.global.val < 2^w at safe
  exact Nat.mod_eq_of_lt (by omega)

/-- The prepared bank cannot expose a write log or a private persistent word. -/
theorem prepared_clean (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (s : TeamOpcode.State w p r) :
    (TeamOpcode.prepare P pub s).2.persistent = 0 ∧ (TeamOpcode.prepare P pub s).2.writes = [] := by
  cases tag : P.tag s.pc with
  | sign | call | callReg => simp [TeamOpcode.prepare, tag, TeamOpcode.State.logged]
  | native =>
    simp only [TeamOpcode.prepare, tag]
    split
    · rename_i ok
      cases hi : P.base.code s.pc <;> simp [ISA.post, TeamOpcode.State.logged]
      simp [hi, TeamOpcode.enabled, TeamOpcode.permitted] at ok
    · exact ⟨rfl,rfl⟩

end TeamSite

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteWork
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Work

open VPVNP BurstRAM RAMTape TeamPrivateFragment
open RAMSerialization (WordRecord)

variable {w H p r k d a m g : ℕ} {hw : 2 ≤ w+1} {Q Γ : Type}

variable {rs : List (WordRecord (w+1))} {input : List Bool} {s : Stacks (Port r k d)}

/-- Replacing only clock and architecture stacks preserves the entire work invariant. -/
theorem Bank.installClock (h : Bank hw H rs input s) (c : Stacks (TeamLocalClock.Port r k)) :
    Bank hw H rs input (installStacks Port.clock s c) := by
  have burst (j) : installStacks Port.clock s c (.burst j) = s (.burst j) :=
    installStacks_outside _ _ (by simp)
  have pr : installStacks Port.clock s c ∘ probe = s ∘ probe := funext fun j => burst _
  have aux (i : Aux) : installStacks Port.clock s c i.port = s i.port := by
    cases i <;> apply installStacks_outside <;> simp [Aux.port]
  refine ⟨fun i => (burst _ ▸ h.short i), (burst _).trans h.scratch,
    fun i => (burst _ ▸ h.lifted i), ?_, fun j => (burst _ ▸ h.fields j),
    fun i => (aux i ▸ h.aux i), (burst _).trans h.raw, ?_, ?_⟩
  · change RecordBuffer.Holds hw H rs ((installStacks Port.clock s c ∘ probe) ∘ _)
    rw [pr]; exact h.buffer
  · exact (installStacks_outside _ _ (by simp)).trans h.temp
  · exact fun j => (installStacks_outside _ _ (by simp)).trans (h.tracks j)

/-- Clearing the previous probe's timestamp preserves the complete workspace. -/
theorem Bank.reset (h : Bank hw H rs input s) :
    Bank hw H rs input (Function.update s (.clock .stamp) []) := by
  have eq := installStacks_eq (fun _ _ he => Port.clock.inj he) s (s ∘ Port.clock) (fun _ => rfl)
  rw [← eq, installStacks_update (fun _ _ he => Port.clock.inj he)]
  exact h.installClock _

/-- The common bank gives all operands and scratch required by one ordinary opcode. -/
theorem Bank.memoryReady (h : Bank hw H rs input s) {pub : Fin k → Word w} {reg : Fin r → Word w}
    {tick : Word w} (registers : s ∘ isa = ISA.bank pub 0 reg [])
    (stamp : s (.clock .stamp) = wordBits tick) (scratch : s (.clock .copyScratch) = []) :
    TeamMemoryCallback.Ready hw H pub reg tick rs (s ∘ memory) :=
  ⟨registers,stamp,scratch,h.short,h.scratch,h.lifted,h.buffer,h.fields⟩

/-- The same blank-input bank can be used for any pair of private-call registers,
including equal registers. The burst cap is supplied by the separate clock bank. -/
theorem Bank.burstReady (h : Ready hw H rs s) (addr len : Fin r) {a q tick cap : Word w}
    (address : s (isa (.reg addr)) = wordBits a) (length : s (isa (.reg len)) = wordBits q)
    (stamp : s (.clock .stamp) = wordBits tick) (maxBurst : s (.clock .maxBurst) = wordBits cap) :
    TeamBurstCallbackSetup.Ready hw H addr len a q tick cap rs (s ∘ Loop.burstPort) := by
  refine ⟨address,length,stamp,maxBurst,?_,h.lifted,h.buffer,h.fields⟩
  intro i hi
  simp only [TeamBurstCallbackSetup.overwritten,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h' <;> subst i
  all_goals first
    | exact h.short _
    | exact h.aux .width
    | exact h.aux .saved
    | exact h.aux .marks
    | exact h.aux .reverse
    | exact h.aux .high
    | exact h.aux (.guard _)
    | (change (s (probe .temp)).length ≤ w; simp [h.scratch])
    | (change (s (.burst .privateInput)).length ≤ w; simp [h.raw])

/-- Mounting the ordinary callback changes precisely the stacks in its port map. -/
theorem installMemory (s : Stacks (Port r k d)) (b : Stacks (TeamMemoryCallback.Port r k)) :
    installStacks memory s b = withMemory s b := by
  apply installStacks_frame memory_injective
  · rintro (i | j | bit) <;> first | cases bit <;> rfl | rfl
  · intro i hi
    cases i with
    | clock j =>
      cases j with
      | isa j => exact (hi (.inl j) rfl).elim
      | stamp => exact (hi (.inr (.inr false)) rfl).elim
      | copyScratch => exact (hi (.inr (.inr true)) rfl).elim
      | _ => rfl
    | burst j =>
      cases j with
      | probe j => exact (hi (.inr (.inl j)) rfl).elim
      | _ => rfl
    | _ => rfl

/-- Ordinary loads and stores replace the emitter prefix and retain the full burst
and private workspace, so either kind of operation may follow. -/
theorem Bank.withMemory {rs' : List (WordRecord (w+1))} {pub : Fin k → Word w}
    {reg : Fin r → Word w} {tick : Word w} {b : Stacks (TeamMemoryCallback.Port r k)}
    (h : Bank hw H rs input s) (out : TeamMemoryCallback.Ready hw H pub reg tick rs' b) :
    Bank hw H rs' input (withMemory s b) := by
  refine ⟨out.short,out.scratch,out.lifted,out.buffer,out.fields,?_,h.raw,h.temp,h.tracks⟩
  intro j; have hj := h.aux j; cases j <;> exact hj

/-- The real loop takes one ordinary memory instruction all the way to its common
resume label. It consumes the previous word's bits, emits the pair, commits the
new register file, and preserves every countdown and the probe timestamp. -/
theorem memory_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (sg : Option Bool) (pc : Fin p) (op : TeamMemoryCallback.Op r) (old : Word w) (suffix : List Bool)
    {s : Stacks (Port r k (m*g))} (h : Ready hw H rs s) (pub : Fin k → Word w)
    (state : TeamOpcode.State w p r) (meter : Fin 6 → Word w) (tick cap : Word w)
    (clock : s ∘ Port.clock = TeamLocalClock.banks pub state.logged meter cap (wordBits tick))
    (free : rs.length+2 ≤ 4*H) :
    ∃ t out, t ≤ 186*w+227 ∧ StackRuns (replay (Loop.code P lib)) t
      (.clock sg (.exit (.callback (memoryExit pc op))), (wordBits old).reverse ++ suffix) s
      (Loop.resume sg pc,suffix) out ∧ Ready hw H (rs ++ TeamMemoryCallback.pair op state.reg tick old) out ∧
      out ∘ Port.clock = TeamLocalClock.banks pub
        (TeamOpcode.State.logged ⟨pc,TeamMemoryCallback.registers op state.reg old⟩) meter cap (wordBits tick) := by
  have ready := h.memoryReady (pub := pub) (reg := state.reg) (tick := tick)
    (funext fun j => congrFun clock (.isa j)) (congrFun clock .stamp) (congrFun clock .copyScratch)
  obtain ⟨t,b,ht,run,out⟩ := TeamMemoryCallback.run op old suffix ready free
  let label := Loop.Label.memory (P := P) (Q := Q) (m := m) (g := g) sg pc op
  have path := TeamLink.replay_lift run (Loop.code P lib) memory memory_injective label s (by
    intro j hj; cases j <;> first | rfl | simp [TeamMemoryCallback.code] at hj)
  have first : StackRuns (replay (Loop.code P lib)) 1
      (.clock sg (.exit (.callback (memoryExit pc op))), (wordBits old).reverse ++ suffix) s
      (label (TeamMemoryCallback.entry op), (wordBits old).reverse ++ suffix) s := by
    cases op <;> exact .cons (.goto rfl) (.nil ..)
  have last : StackRuns (replay (Loop.code P lib)) 1 (label .done,suffix) (withMemory s b)
      (Loop.resume sg pc,suffix) (withMemory s b) := .cons (.goto rfl) (.nil ..)
  rw [installStacks_eq memory_injective s (s ∘ memory) (fun _ => rfl), installMemory] at path
  refine ⟨_,_,by omega,(first.trans path).trans last,h.withMemory out,?_⟩
  funext j
  cases j with
  | isa j => exact congrFun out.registers j
  | stamp => exact out.time
  | copyScratch => exact out.tmp
  | meter j => exact congrFun clock (.meter j)
  | maxBurst => exact congrFun clock .maxBurst

end TeamSite.Work

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteWorkBurst
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Work

open VPVNP BurstRAM RAMTape TeamPrivateFragment
open RAMSerialization (WordRecord)

variable {Q Γ : Type} {r k w p a d m g H : ℕ} {hw : 2 ≤ w+1}
variable {rs : List (WordRecord (w+1))}

/-- Mounting the complete burst leaves all private tape and non-register ISA stacks untouched. -/
theorem installBurst (s : Stacks (Port r k d)) (u : Stacks (TeamBurstCallbackSetup.Port r)) :
    installStacks Loop.burstPort s u = withBurst s u := by
  apply installStacks_frame Loop.burstPort_injective
  · intro j; cases j <;> rfl
  · intro j hj
    cases j with
    | clock j =>
      cases j with
      | isa i =>
        cases i with
        | reg i => exact (hj (.reg i) rfl).elim
        | _ => rfl
      | stamp => exact (hj .stamp rfl).elim
      | maxBurst => exact (hj .maxBurst rfl).elim
      | _ => rfl
    | burst i => exact (hj (.step i) rfl).elim
    | guard i => exact (hj (.guard i) rfl).elim
    | high => exact (hj .high rfl).elim
    | _ => rfl

private theorem burstClock (s : Stacks (Port r k d)) (u : Stacks (TeamBurstCallbackSetup.Port r))
    (regs : ∀ i, u (.reg i) = s (isa (.reg i))) (stamp : u .stamp = s (.clock .stamp))
    (cap : u .maxBurst = s (.clock .maxBurst)) : withBurst s u ∘ Port.clock = s ∘ Port.clock := by
  funext j
  cases j with
  | isa j => cases j with
    | reg i => exact regs i
    | _ => rfl
  | stamp => exact stamp
  | maxBurst => exact cap
  | _ => rfl

/-- A valid physical burst produces the exact record suffix, fills the private
input in chronological order, and retains every clock and architectural port.
Its last transition already enters the real private loader. -/
theorem burst_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (sg : Option Bool) (j : Fin a) (addr len : Fin r) (pc : Fin p)
    {s : Stacks (Port r k (m*g))} (h : Ready hw H rs s) (start length tick cap : Word w)
    (address : s (isa (.reg addr)) = wordBits start) (count : s (isa (.reg len)) = wordBits length)
    (stamp : s (.clock .stamp) = wordBits tick) (maxBurst : s (.clock .maxBurst) = wordBits cap)
    (legal : length.val ≤ cap.val ∧ start.val+length.val ≤ 2^w)
    (free : rs.length+2*length.val ≤ 4*H) (vs : List (Word w)) (hv : vs.length = length.val) (suffix : List Bool) :
    ∃ t out, t ≤ 1 + TeamBurstCallback.entryCost w length.val + TeamBurstProbe.loopTime w length.val 0 ∧
      StackRuns (replay (Loop.code P lib)) t
        (.clock sg (.exit (.callback (.call j addr len pc))), TeamBurstProbe.choices vs++suffix) s
        (.privateCall sg j pc (.load .start),suffix) out ∧
      Bank hw H (rs++TeamBurstProbe.records start tick vs) (TeamPrivateCall.inputBits vs) out ∧
      out ∘ Port.clock = s ∘ Port.clock := by
  let label := Loop.Label.burst (P := P) (Q := Q) (m := m) (g := g) sg j addr len pc
  let resume := Loop.Label.privateCall (P := P) (Q := Q) (m := m) (g := g) sg j pc (.load .start)
  let base := s ∘ Loop.burstPort
  have ready := h.burstReady addr len address count stamp maxBurst
  obtain ⟨t,u,ht,run,step,raw,marks,width,saved,regs,st,cap',guard,high⟩ :=
    TeamBurstCallback.replay_callback (Loop.code P lib) Loop.burstPort Loop.burstPort_injective label resume
      (fun _ => rfl) s ready legal free vs hv suffix
  rw [installStacks_eq Loop.burstPort_injective s base (fun _ => rfl), installBurst] at run
  have first : StackRuns (replay (Loop.code P lib)) 1
      (.clock sg (.exit (.callback (.call j addr len pc))), TeamBurstProbe.choices vs++suffix) s
      (label (TeamBurstCallback.start addr len),TeamBurstProbe.choices vs++suffix) s := .cons (.goto rfl) (.nil ..)
  refine ⟨_,_,by omega,first.trans run,?_,burstClock s u regs st cap'⟩
  refine ⟨?_,step.scratch,step.lifted,step.buffer,step.fields,?_,
    raw.trans (TeamBurstProbe.bytes_eq_inputBits _),h.temp,h.tracks⟩
  · intro i
    cases i with
    | address => rw [show withBurst s u (probe (.operand .address)) = _ from step.address, length_wordBits]
    | tick => rw [show withBurst s u (probe (.operand .tick)) = _ from step.time, length_wordBits]
    | before => rw [show withBurst s u (probe (.operand .before)) = [] from step.before]; simp
    | after => rw [show withBurst s u (probe (.operand .after)) = [] from step.after]; simp
  · intro aux
    cases aux with
    | reverse => change (u (.step .privateReverse)).length ≤ w; rw [show u (.step .privateReverse) = [] from step.bytes]; simp
    | marks => change (u (.step .marks)).length ≤ w; simp [marks]
    | width => change (u (.step .width)).length ≤ w; simp [width]
    | saved => change (u (.step .saved)).length ≤ w; simp [saved]
    | high => change (u .high).length ≤ w; simp [high]
    | guard i =>
      change (u (.guard i)).length ≤ w; rw [guard]
      cases i with
      | length => change (s (isa (.reg len))).length ≤ w; simp [count]
      | address => exact h.aux (.guard .address)
      | cap => exact h.aux (.guard .cap)
      | _ => exact Nat.zero_le _

/-- An invalid burst takes a deterministic finite prefix to a genuine rejecting
halt in the site loop. No RAM-word or private choices are consumed. -/
theorem reject_burst_label (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (sg : Option Bool) (j : Fin a) (addr len : Fin r) (pc : Fin p)
    {s : Stacks (Port r k (m*g))} (h : Ready hw H rs s) (start length tick cap : Word w)
    (address : s (isa (.reg addr)) = wordBits start) (count : s (isa (.reg len)) = wordBits length)
    (stamp : s (.clock .stamp) = wordBits tick) (maxBurst : s (.clock .maxBurst) = wordBits cap)
    (bad : ¬ (length.val ≤ cap.val ∧ start.val+length.val ≤ 2^w)) (suffix : List Bool) :
    ∃ t ≤ 1 + TeamBurstCallback.rejectCost w, ∃ b,
      StackRuns (replay (Loop.code P lib)) t
        (.clock sg (.exit (.callback (.call j addr len pc))),suffix) s ((.burst sg j addr len pc (.entry TeamBurstEntry.rejection)),suffix) b ∧
      Loop.code P lib (.burst sg j addr len pc (.entry TeamBurstEntry.rejection)) = .halt false := by
  let label := Loop.Label.burst (P := P) (Q := Q) (m := m) (g := g) sg j addr len pc
  let resume := Loop.Label.privateCall (P := P) (Q := Q) (m := m) (g := g) sg j pc (.load .start)
  obtain ⟨t,ht,b,run,reject⟩ := TeamBurstCallback.start_invalid_label (Loop.code P lib) Loop.burstPort
    Loop.burstPort_injective label resume (fun _ => rfl) s
    (h.burstReady addr len address count stamp maxBurst) bad
  rw [installStacks_eq Loop.burstPort_injective s (s ∘ Loop.burstPort) (fun _ => rfl)] at run
  have first : StackRuns (replay (Loop.code P lib)) 1
      (.clock sg (.exit (.callback (.call j addr len pc))),suffix) s
      (label (TeamBurstCallback.start addr len),suffix) s := .cons (.goto rfl) (.nil ..)
  exact ⟨_,by omega,_,first.trans (replay_segment run suffix),reject⟩

/-- The native compiler receives exactly one occupied stack, containing the shared
burst argument. Every loader and private tape scratch location is empty. -/
theorem Bank.privateInput {s : Stacks (Port r k (m*g))} {bits : List Bool}
    (h : Bank hw H rs bits s) : s ∘ privateTape = TeamPrivateInput.initial bits := by
  funext i
  rcases i with bit | i
  · cases bit <;> first | exact h.raw | exact h.temp
  · exact h.tracks i

/-- Framing the native interpreter's empty return bank clears its shared raw
input, temporary stack, and all its work tapes. -/
theorem installPrivate (s : Stacks (Port r k (m*g))) :
    installStacks privateTape s (fun _ => []) = clearPrivate s := by
  apply installStacks_frame privateTape_injective
  · rintro (b | i) <;> first | cases b <;> rfl | rfl
  · intro i hi
    cases i with
    | burst j => cases j with
      | privateInput => exact (hi (.inl false) rfl).elim
      | _ => rfl
    | privateTemp => exact (hi (.inl true) rfl).elim
    | track j => exact (hi (.inr j) rfl).elim
    | _ => rfl

/-- A native return preserves the completed physical record prefix. -/
theorem Bank.clearPrivate {s : Stacks (Port r k d)} {bits : List Bool} (h : Bank hw H rs bits s) :
    Ready hw H rs (clearPrivate s) := by
  refine ⟨h.short,h.scratch,h.lifted,h.buffer,h.fields,?_,rfl,rfl,fun _ => rfl⟩
  intro j; have hj := h.aux j; cases j <;> exact hj

/-- Execute the mounted signed native subroutine in the site loop, consume its true
choices, multiply the returned sign, and deliver the common resume label. -/
theorem native_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (sg : Option Bool) (j : Fin a) (pc : Fin p) (vs : List (Word w))
    {s : Stacks (Port r k (m*g))} (h : Bank hw H rs (TeamPrivateCall.inputBits vs) s)
    {n choices sign u} (native : Run (TeamPrivateTape.trackTable (lib j).alphabet (lib j).table)
      n (lib j).start ((lib j).initial vs) choices sign u) (suffix : List Bool) :
    ∃ t ≤ (2*g+4)*(vs.length*w) + n*(3*(m*g)+2) + 2*(m*g)+6,
      StackRuns (replay (Loop.code P lib)) t (.privateCall sg j pc (.load .start),choices++suffix) s
        (Loop.resume (Loop.times sg sign) pc,suffix) (clearPrivate s) := by
  obtain ⟨t,ht,run⟩ := (lib j).run vs native suffix s h.privateInput
  let label := Loop.Label.privateCall (P := P) (Q := Q) (m := m) (g := g) sg j pc
  have lift := TeamLink.replay_lift run (Loop.code P lib) id Function.injective_id label s (by
    intro q hq; cases q <;> first | rfl | simp [Macro.rows,TeamPrivateCompiler.code] at hq)
  have hid (b : Stacks (Port r k (m*g))) : installStacks id s b = b :=
    funext (installStacks_at Function.injective_id s b)
  rw [hid,hid,installPrivate] at lift
  have last : StackRuns (replay (Loop.code P lib)) 1 (label (.result sign),suffix) (clearPrivate s)
      (Loop.resume (Loop.times sg sign) pc,suffix) (clearPrivate s) := .cons (.goto rfl) (.nil ..)
  exact ⟨_,by omega,lift.trans last⟩

/-- Exact joined execution of one valid private-call instruction on the common bank.
The physical record prefix, register/clock frame, chronological choice spelling,
and multiplied sign all survive return to the next instruction. -/
theorem private_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (sg : Option Bool) (j : Fin a) (addr len : Fin r) (pc : Fin p)
    {s : Stacks (Port r k (m*g))} (h : Ready hw H rs s) (start length tick cap : Word w)
    (address : s (isa (.reg addr)) = wordBits start) (count : s (isa (.reg len)) = wordBits length)
    (stamp : s (.clock .stamp) = wordBits tick) (maxBurst : s (.clock .maxBurst) = wordBits cap)
    (legal : length.val ≤ cap.val ∧ start.val+length.val ≤ 2^w)
    (free : rs.length+2*length.val ≤ 4*H) (vs : List (Word w)) (hv : vs.length = length.val)
    {n choices sign u} (native : Run (TeamPrivateTape.trackTable (lib j).alphabet (lib j).table)
      n (lib j).start ((lib j).initial vs) choices sign u) (suffix : List Bool) :
    ∃ t out, t ≤ 1 + TeamBurstCallback.entryCost w length.val + TeamBurstProbe.loopTime w length.val 0 +
        ((2*g+4)*(vs.length*w) + n*(3*(m*g)+2) + 2*(m*g)+6) ∧
      StackRuns (replay (Loop.code P lib)) t
        (.clock sg (.exit (.callback (.call j addr len pc))), TeamBurstProbe.choices vs++(choices++suffix)) s
        (Loop.resume (Loop.times sg sign) pc,suffix) out ∧
      Ready hw H (rs++TeamBurstProbe.records start tick vs) out ∧ out ∘ Port.clock = s ∘ Port.clock := by
  obtain ⟨t,b,ht,burst,ready,clock⟩ := burst_run P lib sg j addr len pc h start length tick cap
    address count stamp maxBurst legal free vs hv (choices++suffix)
  obtain ⟨t',ht',run⟩ := native_run P lib sg j pc vs ready native suffix
  exact ⟨_,_,Nat.add_le_add ht ht',burst.trans run,ready.clearPrivate,clock⟩

end TeamSite.Work

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteCallback
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Work

open VPVNP BurstRAM RAMTape TeamPrivateFragment
open RAMSerialization (WordRecord)
open TeamEventRecords (physicalSlots)

variable {w H p r k a m g : ℕ} {hw : 2 ≤ w+1} {Q Γ : Type}

private theorem encode_negative (b : Bool) : signBit (if b then .minus else .plus) = some b := by
  cases b <;> rfl

private theorem ordinary_budget (w m g fuel : ℕ) : 186*w+227 ≤ eventBudget w m g fuel 0 := by
  unfold eventBudget; simp only [Nat.zero_add,Nat.mul_one,Nat.zero_mul,Nat.mul_zero,Nat.add_zero]; omega

private theorem burst_budget (w m g fuel q n : ℕ) (hn : n ≤ fuel) :
    1 + TeamBurstCallback.entryCost w q + TeamBurstProbe.loopTime w q 0 +
        ((2*g+4)*(q*w) + n*(3*(m*g)+2) + 2*(m*g)+6) ≤ eventBudget w m g fuel q := by
  have h := Nat.mul_le_mul_right (3*(m*g)+2) hn
  unfold eventBudget TeamBurstCallback.entryCost TeamBurstProbe.loopTime
  ring_nf at h ⊢
  omega

private theorem slots_empty (tick : Word w) (bits : List Bool) (weight : TeamRAM.Sign) :
    physicalSlots (w := w) tick.val ⟨.ordinary none,[],bits,weight⟩ = [] := rfl

/-- Every successful RAM event replays on the real charged site with exactly its
old-word and native choices. Its canonical records are appended, the native
successor registers are committed, and its path contribution multiplies the
site sign before the next instruction is entered. -/
theorem callback_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (fuel : ℕ)
    (sg : Option Bool) (out : TeamOpcode.Exit p r a) (bank : PrivateRAM.LogConfig w p r)
    (e : TeamRAM.Event w) (next : TeamOpcode.State w p r) (win : Window w) (tick : Word w)
    (pub : Fin k → Word w) {rs : List (WordRecord (w+1))} {s : Stacks (Port r k (m*g))}
    (work : Ready hw H rs s) (clock : s ∘ Port.clock = win.callbackBank pub bank.reg tick)
    (action : (out.action (fun j => (lib j).eval fuel) bank).action = some e.action)
    (advance : (out.action (fun j => (lib j).eval fuel) bank).advance e.choices e.old = some (next,e.sign))
    (cap : e.action.extra ≤ win.cap.val) (time : tick.val+e.action.extra ≤ 2^w)
    (free : rs.length+2*e.old.length ≤ 4*H) (suffix : List Bool) :
    ∃ t b, t ≤ eventBudget w m g fuel e.action.extra ∧
      StackRuns (replay (Loop.code P lib)) t
        (.clock sg (.exit (.callback out)),eventBits e ++ suffix) s
        (Loop.resume (Loop.times sg (signBit e.sign)) next.pc,suffix) b ∧
      Ready hw H (rs++physicalSlots tick.val e) b ∧ b ∘ Port.clock = win.callbackBank pub next.reg tick := by
  simp only [eventBits,List.append_assoc]
  rcases e with ⟨ac,vs,bits,weight⟩
  have simpleTime : 1 ≤ eventBudget w m g fuel 0 := le_trans (by omega) (ordinary_budget w m g fuel)
  have regs (i) : s (isa (.reg i)) = wordBits (bank.reg i) := congrFun clock (.isa (.reg i))
  have st : s (.clock .stamp) = wordBits tick := congrFun clock .stamp
  have max : s (.clock .maxBurst) = wordBits win.cap := congrFun clock .maxBurst
  cases out with
  | sign negative pc =>
    change some (.ordinary none) = some ac at action
    cases action
    cases bits <;> cases vs <;> try contradiction
    change some (⟨pc,bank.reg⟩, if negative then .minus else .plus) = some (next,weight) at advance
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
    simp only [slots_empty,List.append_nil,encode_negative]
    exact ⟨1,s,simpleTime,.cons (.goto rfl) (.nil ..),work,clock⟩
  | native cb =>
    cases cb with
    | accept | reject | returnState => contradiction
    | next pc =>
      change some (.ordinary none) = some ac at action
      cases action
      cases bits <;> cases vs <;> try contradiction
      change some (⟨pc,bank.reg⟩,.plus) = some (next,weight) at advance
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
      simp only [slots_empty,List.append_nil,times_plus]
      exact ⟨1,s,simpleTime,.cons (.goto rfl) (.nil ..),work,clock⟩
    | choose yes no =>
      change some (.ordinary none) = some ac at action
      cases action
      rcases bits with _ | ⟨b,_ | ⟨_,tail⟩⟩ <;> cases vs <;> try contradiction
      change some (⟨if b then yes else no,bank.reg⟩,.plus) = some (next,weight) at advance
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
      simp only [slots_empty,List.append_nil,times_plus]
      exact ⟨1,s,simpleTime,Loop.choose_run P lib sg yes no b suffix s,work,clock⟩
    | read dst addr pc =>
      change some (.ordinary (some ((bank.reg addr).val,none))) = some ac at action
      cases action
      cases bits <;> rcases vs with _ | ⟨v,_ | ⟨_,tail⟩⟩ <;> try contradiction
      change some (⟨pc, Function.update bank.reg dst v⟩,.plus) = some (next,weight) at advance
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
      obtain ⟨t,b,ht,run,ready,bank'⟩ := memory_run P lib sg pc (.load dst addr) v suffix work pub
        ⟨pc,bank.reg⟩ (TeamTapeHandoff.chargeRegisters win.block win.global win.elapsed 0) tick win.cap clock
        (by simpa using free)
      rw [show TeamMemoryCallback.pair (.load dst addr) bank.reg tick v = _ from
        TeamEventRecords.ordinary_slots (.load dst addr) bank.reg tick v [] .plus] at ready
      simp only [times_plus]
      exact ⟨t,b,ht.trans (ordinary_budget ..),by simpa [TeamBurstProbe.choices,memoryExit] using run,ready,bank'⟩
    | write addr src pc =>
      change some (.ordinary (some ((bank.reg addr).val,some (bank.reg src)))) = some ac at action
      cases action
      cases bits <;> rcases vs with _ | ⟨v,_ | ⟨_,tail⟩⟩ <;> try contradiction
      change some (⟨pc,bank.reg⟩,.plus) = some (next,weight) at advance
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
      obtain ⟨t,b,ht,run,ready,bank'⟩ := memory_run P lib sg pc (.store addr src) v suffix work pub
        ⟨pc,bank.reg⟩ (TeamTapeHandoff.chargeRegisters win.block win.global win.elapsed 0) tick win.cap clock
        (by simpa using free)
      rw [show TeamMemoryCallback.pair (.store addr src) bank.reg tick v = _ from
        TeamEventRecords.ordinary_slots (.store addr src) bank.reg tick v [] .plus] at ready
      simp only [times_plus]
      exact ⟨t,b,ht.trans (ordinary_budget ..),by simpa [TeamBurstProbe.choices,memoryExit] using run,ready,bank'⟩
  | call j addr len pc =>
    change (if (bank.reg addr).val+(bank.reg len).val ≤ 2^w
      then some (.burst (bank.reg addr).val (bank.reg len).val) else none) = some ac at action
    split at action <;> try contradiction
    rename_i legal
    obtain rfl := Option.some.inj action
    change (if vs.length = (bank.reg len).val then ((lib j).eval fuel vs bits).map
      (fun z => (⟨pc,bank.reg⟩,z)) else none) = some (next,weight) at advance
    split at advance <;> try contradiction
    rename_i length
    obtain ⟨z,he,eq⟩ := Option.map_eq_some_iff.mp advance
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨n,hn,sign,u,native,rfl⟩ := ((lib j).eval_iff ..).mp he
    have range : (bank.reg addr).val+vs.length ≤ 2^w := length.symm ▸ legal
    have ticks : tick.val+vs.length ≤ 2^w := length.symm ▸ time
    obtain ⟨t,b,ht,run,ready,bank'⟩ := private_run P lib sg j addr len pc work (bank.reg addr)
      (bank.reg len) tick win.cap (regs addr) (regs len) st max ⟨cap,legal⟩ (length ▸ free)
      vs length native suffix
    have eqSlots := TeamEventRecords.burst_slots (bank.reg addr) tick vs bits (TeamPrivateCall.sign sign) range ticks
    rw [length] at eqSlots
    rw [eqSlots] at ready
    rw [length] at ht
    simp only [signBit_sign]
    exact ⟨_,_,ht.trans (burst_budget _ _ _ _ _ _ hn.le),run,ready,bank'.trans clock⟩

end TeamSite.Work

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteSupplyGuard
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.SupplyRun

open VPVNP RAMTape BurstRAM TeamSiteEvents TeamSiteChoices TeamTapeHandoff

variable {Q Γ : Type} {w p r k a m g : ℕ}

/-- The pre-instruction guard and the prepared opcode read the same burst length. -/
theorem kind_burst (P : TeamOpcode.Program p r k a) (s : TeamOpcode.State w p r) :
    (match TeamLocalClock.Loop.kind P s.pc with
      | .burst len => s.reg len
      | _ => 0) = opcodeBurst P s := by
  cases tag : P.tag s.pc with
  | sign | call | callReg => simp [TeamLocalClock.Loop.kind, tag, opcodeBurst]
  | native => cases h : P.base.code s.pc <;> simp [TeamLocalClock.Loop.kind,tag,h,opcodeBurst]

end TeamSite.SupplyRun

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteSupply
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.SupplyRun

open VPVNP RAMTape BurstRAM TeamSiteEvents TeamSiteChoices

variable {Q Γ : Type} {w p r k a m g : ℕ}

/-- The generated prepared event agrees with the original RAM fetch and its advance.
The next processor instruction gets the suffix following the complete event spelling. -/
theorem decode_iff (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (s : TeamOpcode.State w p r) (c : Window w)
    (supply : Supply) (z : Next w p r) :
    decode P pub lib fuel s c supply = some z ↔
      (P.fetch pub (macros lib fuel) s).action = some z.event.action ∧
      (P.fetch pub (macros lib fuel) s).advance z.event.choices z.event.old = some (z.state,z.event.sign) ∧
      z.event.action.extra ≤ c.cap.val ∧ Prefix supply z.bits := by
  rw [decode, generate_iff, TeamOpcode.prepare_action]

variable {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w} {lib : Fin a → Macro Q Γ m g}
  {fuel : ℕ} {s last : TeamOpcode.State w p r} {c fin : Window w} {supply : Supply}
  {es : List (TeamRAM.Event w)} {verdict : Verdict}

/-- The events before the terminal verdict form a genuine guarded signed RAM chunk. -/
theorem Run.chunk (run : Run P pub lib fuel s c supply es last fin verdict) :
    Chunk (P.fetch pub (macros lib fuel)) s c es last fin := by
  induction run with
  | accept | handoff | rejectGuard | rejectCallback => exact .nil ..
  | cons _ decoded fits _ ih =>
    obtain ⟨ha,hn,hcap,_⟩ := (decode_iff ..).mp decoded
    exact .cons ha hn fits hcap ih

end TeamSite.SupplyRun

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteSupplyBank
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.SupplyRun

open VPVNP BurstRAM RAMTape TeamTapeHandoff

variable {w p r k a : ℕ}

private theorem guarded (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w) (q : Word w) (burst : q = opcodeBurst P s) :
    let result := TeamLocalClock.Loop.afterGuard P pub s c.block c.global c.elapsed q c.cap
    result.2 = expected P pub s c result.1 := by
  intro result
  cases h : decision c.block.val c.global.val q.val with
  | handoff | reject => simp [result,TeamLocalClock.Loop.afterGuard,h,expected,Window.bank]
  | execute =>
    simp only [result,TeamLocalClock.Loop.afterGuard,h,expected]
    funext u
    obtain ⟨persist,writes⟩ := prepared_clean P pub s
    cases u with
    | isa j => simp [TeamLocalClock.banks, Window.callbackBank, ISA.configBank,persist,writes]
    | meter j => simp [TeamLocalClock.banks, Window.callbackBank,Window.charge,burst]
    | stamp | copyScratch | maxBurst => rfl

private theorem bank_exit (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w) :
    outputBank P pub s c = expected P pub s c (exit P pub s c) := by
  have burst := kind_burst P s
  cases h : TeamLocalClock.Loop.kind P s.pc with
  | accept | reject => simp [outputBank,exit,TeamLocalClock.Loop.result,h,expected,Window.bank]
  | ordinary =>
    exact (show (TeamLocalClock.Loop.result P pub s c.block c.global c.elapsed c.cap).2 = _ by
      simpa only [outputBank,exit,TeamLocalClock.Loop.result,h] using guarded P pub s c 0 (by simpa only [h] using burst))
  | burst len =>
    by_cases cap : s.reg len ≤ c.cap
    · simpa only [outputBank,exit,TeamLocalClock.Loop.result,h,cap,↓reduceIte] using
        guarded P pub s c (s.reg len) (by simpa only [h] using burst)
    · simp [outputBank,exit,TeamLocalClock.Loop.result,h,cap,expected,Window.bank]

/-- Terminal acceptance, a refused handoff, and pre-instruction rejection each preserve
the complete architectural registers and both countdowns. -/
theorem noncallback_bank (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w)
    (terminal : ∀ out, exit P pub s c ≠ .callback out) :
    outputBank P pub s c = c.bank pub s := by
  rw [bank_exit]
  cases h : exit P pub s c with
  | accepted | reject | handoff => rfl
  | callback out => exact (terminal out h).elim

/-- Every admitted callback sees the prepared architecture, charged clock and exact
first-probe word. No valid-event or positive-sign hypothesis is required. -/
theorem callback_bank (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w) (out : TeamOpcode.Exit p r a)
    (admitted : exit P pub s c = .callback out) :
    outputBank P pub s c = (c.charge (opcodeBurst P s).val).callbackBank pub (TeamOpcode.prepare P pub s).2.reg c.first := by
  rw [bank_exit,admitted]; rfl

end TeamSite.SupplyRun

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteSupplyChunk
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.SupplyRun

open VPVNP RAMTape BurstRAM TeamSiteEvents TeamSiteChoices TeamTapeHandoff

variable {Q Γ : Type} {w p r k a m g : ℕ} {P : TeamOpcode.Program p r k a}
  {pub : Fin k → Word w} {lib : Fin a → Macro Q Γ m g} {fuel : ℕ}
  {s last : TeamOpcode.State w p r} {c fin : Window w} {supply : Supply}
  {es : List (TeamRAM.Event w)} {verdict : Verdict}

/-- The terminal check on the remaining supply follows all complete event spellings. -/
theorem Run.stopped (h : Run P pub lib fuel s c supply es last fin verdict) :
    Run P pub lib fuel last fin (drop supply (chunkBits es).length) [] last fin verdict := by
  induction h with
  | accept t => exact .accept t
  | handoff t => exact .handoff t
  | rejectGuard t => exact .rejectGuard t
  | rejectCallback t failed reason =>
    simpa only [chunkBits,List.flatMap_nil,List.length_nil,drop_zero] using
      Run.rejectCallback (lib := lib) (fuel := fuel) t failed reason
  | @cons s c sup z es last fin verdict _ _ _ _ ih =>
    rw [drop_drop] at ih
    simpa only [chunkBits,List.flatMap_cons,List.length_append,Next.bits,eventBits] using ih

end TeamSite.SupplyRun

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteRun
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape TeamPrivateFragment TeamTapeHandoff
open BurstRAM (Word wordBits)
open RAMSerialization (WordRecord)
open TeamRAM (Event)
open TeamEventRecords (physicalSlots)

variable {Q Γ : Type} {w p r k a m g H : ℕ} {hw : 2 ≤ w+1}

/-- The sort buffer uses two records per logical probe, within its reserved ticks. -/
theorem slots_length_le (t : ℕ) (e : Event w) : (physicalSlots t e).length ≤ 2*(1+e.action.extra) := by
  have pairs {v : ℕ} (xs : List (TeamRecords.Record (Word v))) :
      (xs.flatMap TeamRecords.pair).length = 2*xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, ih]
      change 2+2*xs.length = 2*(xs.length+1); omega
  simp only [physicalSlots, TeamEventRecords.physicalFields, List.length_map, pairs]
  apply Nat.mul_le_mul_left
  simp only [TeamEventRecords.eventFields, List.length_zipWith, TeamEventRecords.access_length]
  cases e.action with
  | ordinary x => cases x <;> simp [TeamTranscript.Action.extra]
  | burst x q => simp [TeamTranscript.Action.extra]

private theorem old_length_le {S : Type*} (i : TeamRAM.Instr w S) (e : Event w) (s : S)
    (act : i.action = some e.action) (go : i.advance e.choices e.old = some (s,e.sign)) :
    e.old.length ≤ 1+e.action.extra := by
  rw [← TeamEventRecords.arity_of_advance i e s act go 0, TeamEventRecords.access_length]
  cases e.action with
  | ordinary x => cases x <;> simp [TeamTranscript.Action.extra]
  | burst x q => simp [TeamTranscript.Action.extra]

private theorem charged_result (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (M : TeamOpcode.Macros w a) (s : TeamOpcode.State w p r) (c : Window w) (e : Event w)
    (act : (P.fetch pub M s).action = some e.action) (cap : e.action.extra ≤ c.cap.val)
    (fits : c.Fits e.action.extra) :
    TeamLocalClock.Loop.result P pub s c.block c.global c.elapsed c.cap =
      (.callback (TeamOpcode.prepare P pub s).1,
       (c.charge e.action.extra).callbackBank pub (TeamOpcode.prepare P pub s).2.reg c.first) := by
  let q := opcodeBurst P s
  have hq : q.val = e.action.extra := opcodeBurst_eq P pub M s _ act
  have gate : decision c.block.val c.global.val q.val = .execute := (decision_execute_iff ..).2 (hq ▸ fits)
  rw [result_action P pub M s c _ act cap, TeamLocalClock.Loop.afterGuard, gate]
  change (TeamLocalClock.Loop.Exit.callback _, TeamLocalClock.banks _ _ _ _ _) = _
  rw [Prod.mk.injEq, and_iff_right rfl]
  funext u
  obtain ⟨persist,writes⟩ := prepared_clean P pub s
  cases u with
  | isa j => simp [TeamLocalClock.banks, Window.callbackBank, ISA.configBank, persist, writes]
  | meter j => simp [TeamLocalClock.banks, Window.callbackBank, Window.charge, ← hq, q]
  | stamp | copyScratch | maxBurst => rfl

/-- Clearing a callback timestamp restores the actual canonical fetch bank, with the
returned register state and already charged countdowns. -/
theorem reset_clock (c : Window w) (pub : Fin k → Word w) (s : TeamOpcode.State w p r) (tick : Word w)
    {d : ℕ} (b : Stacks (Port r k d)) (h : b ∘ Port.clock = c.callbackBank pub s.reg tick) :
    Function.update b (.clock .stamp) [] ∘ Port.clock = c.bank pub s := by
  funext u
  by_cases hu : u = .stamp
  · subst u; simp [Window.bank, TeamLocalClock.bank, TeamLocalClock.banks]
  · have ne : (Port.clock u : Port r k d) ≠ .clock .stamp := fun e => hu (Port.clock.inj e)
    rw [Function.comp_apply, Function.update_of_ne ne, show b (.clock u) = c.callbackBank pub s.reg tick u from congrFun h u]
    cases u <;> first | rfl | contradiction

/-- One full charged native instruction, with no hidden choices in dispatch or reset.
The output is ready for any subsequent instruction on the same bank. -/
theorem event_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (fuel : ℕ)
    (pub : Fin k → Word w) (s next : TeamOpcode.State w p r) (c : Window w) (sg : Option Bool)
    (e : Event w) (rs : List (WordRecord (w+1))) (base : Stacks (Port r k (m*g))) (rest : List Bool)
    (safe : c.Safe) (fits : c.Fits e.action.extra) (cap : e.action.extra ≤ c.cap.val)
    (act : (P.fetch pub (fun j => (lib j).eval fuel) s).action = some e.action)
    (go : (P.fetch pub (fun j => (lib j).eval fuel) s).advance e.choices e.old = some (next,e.sign))
    (clock : base ∘ Port.clock = c.bank pub s) (ready : Work.Ready hw H rs base)
    (space : rs.length+2*c.block.val ≤ 4*H) :
    ∃ n out, n ≤ instructionBudget w m g fuel e.action.extra ∧
      StackRuns (replay (Loop.code P lib)) n (.clock sg (.enter s.pc),eventBits e++rest) base
        (.clock (Loop.times sg (signBit e.sign)) (.enter next.pc),rest) out ∧
      Work.Ready hw H (rs++physicalSlots (c.elapsed.val+1) e) out ∧
      out ∘ Port.clock = (c.charge e.action.extra).bank pub next ∧
      (rs++physicalSlots (c.elapsed.val+1) e).length + 2*(c.charge e.action.extra).block.val ≤ 4*H := by
  let M : TeamOpcode.Macros w a := fun j => (lib j).eval fuel
  let prep := TeamOpcode.prepare P pub s
  let win := c.charge e.action.extra
  let ticks := c.first
  let cb := win.callbackBank pub prep.2.reg ticks
  let mid := installStacks Port.clock base cb
  have cr := charged_result P pub M s c e act cap fits
  obtain ⟨n,hn,guard⟩ := Loop.clock_run P lib sg pub s c.block c.global c.elapsed c.cap safe base clock (eventBits e++rest)
  rw [cr] at guard
  have cm : mid ∘ Port.clock = cb := funext fun u => installStacks_at (fun _ _ he => Port.clock.inj he) ..
  rw [← TeamOpcode.prepare_action] at act go
  have first := c.first_val safe fits
  obtain ⟨hblock,_,htime,hs⟩ := c.charged_values e.action.extra safe fits
  have tickBound : ticks.val+e.action.extra ≤ 2^w := by
    have he := (c.charge e.action.extra).elapsed.isLt
    change c.first.val + _ ≤ _; rw [first]; omega
  have count := old_length_le _ _ _ act go
  have room := fits.1
  obtain ⟨t,b,ht,callback,hr,cbank⟩ := Work.callback_run P lib fuel sg prep.1 prep.2 e next win ticks pub
    (ready.installClock cb) cm act go cap tickBound (by omega) rest
  have reset := Loop.reset_run P lib (Loop.times sg (signBit e.sign)) next.pc b rest
  have tickLen : (b (.clock .stamp)).length = w := (congrArg List.length (congrFun cbank .stamp)).trans (BurstRAM.length_wordBits _)
  rw [tickLen] at reset
  rw [show ticks.val = c.elapsed.val+1 from first] at hr
  refine ⟨_,_,Nat.add_le_add_right (Nat.add_le_add hn ht) _, (guard.trans callback).trans reset,hr.reset,
    reset_clock win pub next ticks b cbank,?_⟩
  rw [List.length_append,hblock]
  have hlen := slots_length_le (c.elapsed.val+1) e
  omega

end TeamSite

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteChunkRun
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape TeamPrivateFragment TeamRAM
open BurstRAM (Word)
open RAMSerialization (WordRecord)

variable {Q Γ : Type} {w p r k a m g H : ℕ} {hw : 2 ≤ w+1}

/-- The complete chronological native block replays from the actual register, countdown
and record bank. Every subsequent continuation receives the untouched suffix of choice
bits and the unmodified order of the accumulated typed sorter slots. -/
theorem Chunk.run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (fuel : ℕ) (pub : Fin k → Word w) {s last : TeamOpcode.State w p r} {c fin : Window w}
    {es : List (Event w)} (chunk : Chunk (P.fetch pub (fun j => (lib j).eval fuel)) s c es last fin)
    (sg : Option Bool) (rs : List (WordRecord (w+1))) (base : Stacks (Port r k (m*g))) (rest : List Bool)
    (safe : c.Safe) (clock : base ∘ Port.clock = c.bank pub s) (ready : Work.Ready hw H rs base)
    (space : rs.length+2*c.block.val ≤ 4*H) :
    ∃ n out, n ≤ Work.chunkBudget w m g fuel es ∧
      StackRuns (replay (Loop.code P lib)) n (.clock sg (.enter s.pc),chunkBits es++rest) base
        (.clock (chunkSign sg es) (.enter last.pc),rest) out ∧
      Work.Ready hw H (rs++chunkSlots (c.elapsed.val+1) es) out ∧
      out ∘ Port.clock = fin.bank pub last ∧
      (rs++chunkSlots (c.elapsed.val+1) es).length + 2*fin.block.val ≤ 4*H := by
  induction chunk generalizing sg rs base with
  | nil =>
    refine ⟨0,base,le_rfl,.nil ..,?_,clock,?_⟩ <;> simpa only [chunkSlots,TeamEventRecords.historySlots,List.append_nil]
  | @cons s c e next es last fin act go fits cap later ih =>
    obtain ⟨n,b,hn,first,hb,cb,room⟩ := event_run P lib fuel pub s next c sg e rs base
      (chunkBits es++rest) safe fits cap act go clock ready space
    obtain ⟨_,_,time,hs⟩ := c.charged_values e.action.extra safe fits
    obtain ⟨t,out,ht,tail,ready',bank',space'⟩ := ih (Loop.times sg (signBit e.sign)) _ b hs cb hb room
    have stamp : (c.charge e.action.extra).elapsed.val + 1 = c.elapsed.val+1+(1+e.action.extra) := by omega
    refine ⟨n+t,out,Nat.add_le_add hn ht,?_,?_,bank',?_⟩
    · simpa only [chunkBits, List.flatMap_cons, List.append_assoc, chunkSign, List.foldl_cons] using first.trans tail
    · simpa only [chunkSlots,TeamEventRecords.historySlots, stamp, List.append_assoc] using ready'
    · simpa only [chunkSlots,TeamEventRecords.historySlots, stamp, List.append_assoc] using space'

end TeamSite

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteStop
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.SupplyRun

open VPVNP RAMTape TeamPrivateFragment TeamSiteChoices
open BurstRAM (Word wordBits)
open TeamRAM (Event)
open RAMSerialization (WordRecord)

variable {Q Γ : Type} {w p r k a m g H : ℕ} {hw : 2 ≤ w+1}

private theorem noncallback_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (pub : Fin k → Word w) (s : TeamOpcode.State w p r) (c : Window w) (sg : Option Bool)
    (ex : TeamLocalClock.Loop.Exit p r a) (q : Loop.Label P Q m g)
    (guard : exit P pub s c = ex) (terminal : ∀ out, ex ≠ .callback out)
    (row : Loop.code P lib (.clock sg (.exit ex)) = .goto q) (base : Stacks (Port r k (m*g))) (suffix : List Bool)
    (safe : c.Safe) (clock : base ∘ Port.clock = c.bank pub s) :
    ∃ n ≤ Work.closeBudget w, StackRuns (replay (Loop.code P lib)) n
      (.clock sg (.enter s.pc),suffix) base (q,suffix) base := by
  obtain ⟨t,ht,run⟩ := Loop.clock_run P lib sg pub s c.block c.global c.elapsed c.cap safe base clock suffix
  change StackRuns (replay (Loop.code P lib)) _ _ _ (.clock sg (.exit (exit P pub s c)),suffix) (installStacks Port.clock base (outputBank P pub s c)) at run
  rw [guard, noncallback_bank P pub s c (fun o => guard ▸ terminal o),
    installStacks_eq (fun _ _ he => Port.clock.inj he) base _ (congrFun clock)] at run
  have go : StackRuns (replay (Loop.code P lib)) 1 (.clock sg (.exit ex),suffix) base (q,suffix) base :=
    replay_segment (.cons (.goto row) (.nil ..)) suffix
  exact ⟨t+1,by unfold Work.closeBudget; omega,run.trans go⟩

private theorem invalid_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (sg : Option Bool) (pc : Fin p) (bank : BurstRAM.PrivateRAM.LogConfig w p r)
    (out : TeamOpcode.Exit p r a) (bad : Invalid bank out) (win : Window w) (tick : Word w)
    (pub : Fin k → Word w) (rs : List (WordRecord (w+1))) (base : Stacks (Port r k (m*g)))
    (ready : Work.Ready hw H rs base) (clock : base ∘ Port.clock = win.callbackBank pub bank.reg tick)
    (suffix : List Bool) :
    ∃ t q b, t ≤ 1+TeamBurstCallback.rejectCost w ∧
      StackRuns (replay (Loop.code P lib)) t (.clock sg (.exit (.callback out)),suffix) base (q,suffix) b ∧
      Outcome P lib sg pc q .reject := by
  cases bad with
  | nativeReject | nativeReturn =>
    exact ⟨1,.reject,base,Nat.le_add_right ..,.cons (.goto rfl) (.nil ..),rfl,fun _ _ => by simp⟩
  | badAddress j addr len next overflow =>
    obtain ⟨t,ht,b,run,halt⟩ := Work.reject_burst_label P lib sg j addr len next ready
      (bank.reg addr) (bank.reg len) tick win.cap (congrFun clock (.isa (.reg addr)))
      (congrFun clock (.isa (.reg len))) (congrFun clock .stamp) (congrFun clock .maxBurst)
      (fun h => Nat.not_le_of_lt overflow h.2) suffix
    exact ⟨t,_,b,ht,run,halt,fun _ _ => by simp⟩

/-- Every stopping case of the source loop has its exact physical path on the unchanged
remaining choice stream. Successful terminal cases leave all machine data intact. -/
theorem stop_run (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (s : TeamOpcode.State w p r) (c : Window w)
    (supply : Supply) (v : Verdict) (halt : Run P pub lib fuel s c supply [] s c v)
    (sg : Option Bool) (rs : List (WordRecord (w+1))) (base : Stacks (Port r k (m*g))) (suffix : List Bool)
    (safe : c.Safe) (clock : base ∘ Port.clock = c.bank pub s) (ready : Work.Ready hw H rs base) :
    ∃ t q b, t ≤ Work.closeBudget w ∧
      StackRuns (replay (Loop.code P lib)) t (.clock sg (.enter s.pc),suffix) base (q,suffix) b ∧
      Outcome P lib sg s.pc q v ∧ (v ≠ .reject → b = base) := by
  cases halt with
  | accept h =>
    obtain ⟨t,ht,run⟩ := noncallback_run P lib pub s c sg _ (.close sg none) h (fun _ => by simp) rfl base suffix safe clock
    exact ⟨t,_,base,ht,run,rfl,fun _ => rfl⟩
  | handoff h =>
    obtain ⟨t,ht,run⟩ := noncallback_run P lib pub s c sg _ (.close sg (some s.pc)) h (fun _ => by simp) rfl base suffix safe clock
    exact ⟨t,_,base,ht,run,rfl,fun _ => rfl⟩
  | rejectGuard h =>
    obtain ⟨t,ht,run⟩ := noncallback_run P lib pub s c sg _ .reject h (fun _ => by simp) rfl base suffix safe clock
    exact ⟨t,_,base,ht,run,⟨rfl,fun _ _ => by simp⟩,fun _ => rfl⟩
  | rejectCallback admitted _ reason =>
    let win := c.charge (opcodeBurst P s).val
    let cb := win.callbackBank pub (TeamOpcode.prepare P pub s).2.reg c.first
    let mid := installStacks Port.clock base cb
    obtain ⟨t,ht,guard⟩ := Loop.clock_run P lib sg pub s c.block c.global c.elapsed c.cap safe base clock suffix
    change StackRuns (replay (Loop.code P lib)) _ _ _ (.clock sg (.exit (exit P pub s c)),suffix) (installStacks Port.clock base (outputBank P pub s c)) at guard
    rw [admitted, callback_bank P pub s c _ admitted] at guard
    have hb : mid ∘ Port.clock = cb := funext fun j => installStacks_at (fun _ _ he => Port.clock.inj he) ..
    obtain ⟨u,q,b,hu,run,failed⟩ := invalid_run P lib sg s.pc _ _ reason win c.first pub rs mid (ready.installClock cb) hb suffix
    exact ⟨t+u,q,b,by unfold Work.closeBudget; omega,guard.trans run,failed,fun h => (h rfl).elim⟩

/-- Every complete source execution, including any rejected one, consumes its precise
choice spelling in the actual site loop. A successful closure retains the full record
and clock output for the physical outgoing frame and sorting tests. -/
theorem Run.replay (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) {s last : TeamOpcode.State w p r} {c fin : Window w}
    {supply : Supply} {es : List (Event w)} {v : Verdict} (run : Run P pub lib fuel s c supply es last fin v)
    (sg : Option Bool) (rs : List (WordRecord (w+1))) (base : Stacks (Port r k (m*g))) (suffix : List Bool)
    (safe : c.Safe) (clock : base ∘ Port.clock = c.bank pub s) (ready : Work.Ready hw H rs base)
    (space : rs.length+2*c.block.val ≤ 4*H) :
    ∃ t q b, t ≤ Work.chunkBudget w m g fuel es + Work.closeBudget w ∧
      StackRuns (TeamPrivateFragment.replay (Loop.code P lib)) t (.clock sg (.enter s.pc),chunkBits es++suffix) base (q,suffix) b ∧
      Outcome P lib (chunkSign sg es) last.pc q v ∧ (v ≠ .reject →
        Work.Ready hw H (rs++chunkSlots (c.elapsed.val+1) es) b ∧ b ∘ Port.clock = fin.bank pub last) := by
  have ch := run.chunk
  obtain ⟨n,mid,hn,body,hwork,hclock,_⟩ := ch.run P lib fuel pub sg rs base suffix safe clock ready space
  obtain ⟨t,q,b,ht,stop,ok,steady⟩ := stop_run P pub lib fuel last fin _ v run.stopped (chunkSign sg es)
    _ mid suffix (ch.clock safe).2.2.1 hclock hwork
  exact ⟨n+t,q,b,Nat.add_le_add hn ht,body.trans stop,ok,fun h => steady h ▸ ⟨hwork,hclock⟩⟩

end TeamSite.SupplyRun

end BorderVNP
end Computability
end OAI

end

theorem solution : type_of% @OAI.Computability.BorderVNP.TeamSite.SupplyRun.Run.replay := @OAI.Computability.BorderVNP.TeamSite.SupplyRun.Run.replay
