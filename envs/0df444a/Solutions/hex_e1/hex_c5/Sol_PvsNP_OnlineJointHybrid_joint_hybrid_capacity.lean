-- Prove2me | solution 1 for PvsNP.OnlineJointHybrid.joint_hybrid_capacity
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T12:15:20.366528+00:00
-- url     : https://prove2.me/submissions/e35cf268-dec1-4b3c-af48-e79d29bb92ae

import Definitions.hex_ee.hex_05.Def_JointInputBlockRun

set_option autoImplicit false

namespace PvsNP.OnlineWindowIO

theorem OnlineRun.append {S A : Type} {M : OnlineMachine S A} {a b c : OnlineConfig S A}
    {n m : ℕ} (first : OnlineRun M a b n) (rest : OnlineRun M b c m) :
    OnlineRun M a c (n+m) := by
  induction first with
  | refl => simpa using rest
  | next h _ ih => simpa [Nat.add_right_comm] using OnlineRun.next h (ih rest)

end PvsNP.OnlineWindowIO

namespace PvsNP.OnlineJointHybrid

open WorkBoundarySplice OnlineWindowIO

variable {Q A : Type}

theorem BlockRun.append_suffix {M : OnlineMachine Q A} {a b : Config Q A}
    {block : List Bool} {ticks : ℕ} (run : BlockRun M a block b ticks) (suffix : List Bool) :
    OnlineRun M (a,block++suffix) (b,suffix) ticks := by
  induction run with
  | empty c => exact .refl _
  | @next a c bit rest q symbol move eat ticks cmd tail ih =>
    apply OnlineRun.next ?_ ih
    cases eat <;> simp [onlineStep,cmd,unreadAfter]

/-- Ordered concatenation of the finitely many input blocks. -/
def assemble : {n : ℕ} → (Fin n → List Bool) → List Bool
  | 0, _ => []
  | _+1, words => words 0 ++ assemble (fun j => words j.succ)

theorem assemble_injective_of_lengths {n : ℕ} {u v : Fin n → List Bool}
    (lengths : ∀ i, (u i).length = (v i).length) (same : assemble u = assemble v) : u = v := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    change u 0 ++ assemble (fun i => u i.succ) = v 0 ++ assemble (fun i => v i.succ) at same
    have first : u 0 = v 0 := by
      have eq := congrArg (List.take (u 0).length) same
      have takeRight :
          (v 0 ++ assemble (fun i => v i.succ)).take (u 0).length = v 0 := by
        rw [lengths 0,List.take_left]
      rwa [List.take_left,takeRight] at eq
    have after : assemble (fun i => u i.succ) = assemble (fun i => v i.succ) :=
      List.append_cancel_left (first ▸ same)
    have eq := ih (fun i => lengths i.succ) after
    funext i
    refine Fin.cases first (fun j => congrFun eq j) i

theorem assemble_length {n : ℕ} (w : Fin n → List Bool) :
    (assemble w).length = ∑ i, (w i).length := by
  induction n with
  | zero => simp [assemble]
  | succ n ih => rw [Fin.sum_univ_succ]; simp only [assemble,List.length_append,ih]

/-- Every choice of compatible time windows executes, with the sum of the
chosen segment clocks. The number of steps can vary with each choice. -/
theorem assembled_runs {M : OnlineMachine Q A} {n : ℕ}
    (configs : Fin (n+1) → Config Q A) (words : Fin n → List Bool)
    (clocks : Fin n → ℕ) (pieces : ∀ i, BlockRun M (configs i.castSucc) (words i)
      (configs i.succ) (clocks i))
    (suffix : List Bool) :
    OnlineRun M (configs 0,assemble words ++ suffix) (configs (Fin.last n),suffix)
      (∑ i, clocks i) := by
  induction n with
  | zero => simp [assemble]; exact .refl _
  | succ n ih =>
    let next : Fin (n+1) → Config Q A := fun i => configs i.succ
    have tail := ih next (fun i => words i.succ) (fun i => clocks i.succ)
      (fun i => pieces i.succ)
    have head := (pieces 0).append_suffix (assemble (fun i => words i.succ) ++ suffix)
    have joined := head.append tail
    rw [Fin.sum_univ_succ]
    simpa only [assemble,List.append_assoc,next,Fin.castSucc_zero,Fin.succ_last] using joined

/-- Simultaneously spliced windows pay one joint accepting-code budget.
The preserved front identifies the anchor. All windows for an anchor
use fixed input-block lengths and common complete work endpoints. -/
theorem joint_hybrid_capacity {M : OnlineMachine Q A} {G Code : Type}
    [Fintype G] [Fintype Code] {n : ℕ}
    (Choice : G → Fin n → Type) [∀ g i, Fintype (Choice g i)]
    (start : Config Q A) (pre : G → List Bool) (preLen : ℕ)
    (preLength : ∀ g, (pre g).length = preLen) (identifies : Function.Injective pre)
    (configs : G → Fin (n+1) → Config Q A) (preClock : G → ℕ)
    (preRun : ∀ g, BlockRun M start (pre g) (configs g 0) (preClock g))
    (blk : ∀ g i, Choice g i → List Bool)
    (blkLen : G → Fin n → ℕ)
    (fixed : ∀ g i v, (blk g i v).length = blkLen g i)
    (distinct : ∀ g i, Function.Injective (blk g i))
    (clock : ∀ g i, Choice g i → ℕ)
    (piece : ∀ g i v, BlockRun M (configs g i.castSucc) (blk g i v)
      (configs g i.succ) (clock g i v))
    (trailer : G → List Bool) (finish : G → Config Q A) (trailerClock : G → ℕ)
    (postRun : ∀ g, OnlineRun M (configs g (Fin.last n),trailer g) (finish g,[]) (trailerClock g))
    (N : ℕ) (total : ∀ g, preLen + (∑ i, blkLen g i) + (trailer g).length = N)
    (Accept : Q → Prop) (accepts : ∀ g, Accept (finish g).state)
    (halts : ∀ g, onlineStep M (finish g,[]) = none) (decode : Code → List Bool)
    (sound : ∀ w z t, w.length = N → OnlineRun M (start,w) z t → onlineStep M z = none →
      Accept z.1.state → ∃ c, decode c = w) :
    (∑ g, ∏ i, Fintype.card (Choice g i)) ≤ Fintype.card Code := by
  classical
  let In := Σ g, ∀ i, Choice g i
  let hybrid (x : In) :=
    pre x.1 ++ (assemble (fun i => blk x.1 i (x.2 i)) ++ trailer x.1)
  have fits (x : In) : ∃ c, decode c = hybrid x := by
    let words : Fin n → List Bool := fun i => blk x.1 i (x.2 i)
    let time : Fin n → ℕ := fun i => clock x.1 i (x.2 i)
    have mid := assembled_runs (configs x.1) words time (fun i => piece x.1 i (x.2 i)) (trailer x.1)
    have head := (preRun x.1).append_suffix (assemble words ++ trailer x.1)
    have run := (head.append mid).append (postRun x.1)
    have len : (hybrid x).length = N := by
      simpa only [hybrid,List.length_append,preLength,assemble_length,fixed,Nat.add_assoc]
        using total x.1
    exact sound (hybrid x) (finish x.1,[]) _ len run (halts x.1) (accepts x.1)
  have keys : Function.Injective hybrid := by
    rintro ⟨g,u⟩ ⟨h,v⟩ equal
    change pre g ++ (assemble (fun i => blk g i (u i)) ++ trailer g) =
      pre h ++ (assemble (fun i => blk h i (v i)) ++ trailer h) at equal
    have left (g : G) (tail : List Bool) : List.take preLen (pre g ++ tail) = pre g := by
      rw [← preLength g,List.take_left]
    have front := congrArg (List.take preLen) equal
    simp only [left] at front
    have gh := identifies front
    subst h
    have same := List.append_cancel_right (List.append_cancel_left equal)
    have files := assemble_injective_of_lengths
      (fun i => (fixed g i (u i)).trans (fixed g i (v i)).symm) same
    have choices : u = v := funext (fun i => distinct g i (congrFun files i))
    cases choices
    rfl
  let encode (x : In) := (fits x).choose
  have inj : Function.Injective encode := by
    intro x y eq
    apply keys
    rw [← (fits x).choose_spec,← (fits y).choose_spec]
    exact congrArg decode eq
  simpa only [In,Fintype.card_sigma,Fintype.card_pi] using Fintype.card_le_of_injective encode inj

end PvsNP.OnlineJointHybrid

open PvsNP PvsNP.OnlineJointHybrid PvsNP.WorkBoundarySplice PvsNP.OnlineWindowIO

variable {Q A : Type} in
theorem solution {M : OnlineMachine Q A} {G Code : Type}
    [Fintype G] [Fintype Code] {n : ℕ}
    (Choice : G → Fin n → Type) [∀ g i, Fintype (Choice g i)]
    (start : Config Q A) (pre : G → List Bool) (preLen : ℕ)
    (preLength : ∀ g, (pre g).length = preLen) (identifies : Function.Injective pre)
    (configs : G → Fin (n+1) → Config Q A) (preClock : G → ℕ)
    (preRun : ∀ g, BlockRun M start (pre g) (configs g 0) (preClock g))
    (blk : ∀ g i, Choice g i → List Bool)
    (blkLen : G → Fin n → ℕ)
    (fixed : ∀ g i v, (blk g i v).length = blkLen g i)
    (distinct : ∀ g i, Function.Injective (blk g i))
    (clock : ∀ g i, Choice g i → ℕ)
    (piece : ∀ g i v, BlockRun M (configs g i.castSucc) (blk g i v)
      (configs g i.succ) (clock g i v))
    (trailer : G → List Bool) (finish : G → Config Q A) (trailerClock : G → ℕ)
    (postRun : ∀ g, OnlineRun M (configs g (Fin.last n),trailer g) (finish g,[]) (trailerClock g))
    (N : ℕ) (total : ∀ g, preLen + (∑ i, blkLen g i) + (trailer g).length = N)
    (Accept : Q → Prop) (accepts : ∀ g, Accept (finish g).state)
    (halts : ∀ g, onlineStep M (finish g,[]) = none) (decode : Code → List Bool)
    (sound : ∀ w z t, w.length = N → OnlineRun M (start,w) z t → onlineStep M z = none →
      Accept z.1.state → ∃ c, decode c = w) :
    (∑ g, ∏ i, Fintype.card (Choice g i)) ≤ Fintype.card Code :=
  joint_hybrid_capacity Choice start pre preLen preLength identifies configs preClock preRun
    blk blkLen fixed distinct clock piece trailer finish trailerClock postRun N total Accept accepts
    halts decode sound

#print axioms solution
