-- Prove2me | solution 1 for DynApproxIdx.Main.native_commit_fixed_scale_operation
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T22:52:42.91841+00:00
-- url     : https://prove2.me/submissions/4c6e042f-2c95-45d9-a049-a65c742a5842

import Definitions.hex_20.hex_fd.Def_DynApproxIdx_Main_NativeCommitFixedScaleOperation
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeCommitFixedScaleOperation DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.FixedScaleDispatch (increment)
set_option maxHeartbeats 1500000

private theorem lengthCode (b : Block) (pc : ℕ) : (b.code pc).length=b.size := by
  induction b generalizing pc <;> simp [Block.code,Block.size, *] <;> omega

private theorem consecutive {w} (P : Program) (η : ℕ→BitVec w) (s : Config w) (i j : ℕ) :
    run P η s (i+j)=run P η (run P η s i) j := by
  rw [Nat.add_comm i j,run,Function.iterate_add_apply]
  rfl

private theorem firstComplete {w} (P : Program) (η : ℕ→BitVec w) (s : Config w) (t : ℕ)
    (done : IsCompleted P (run P η s t)) (earlier : ∀j<t,¬IsCompleted P (run P η s j)) :
    complete P η s=some (run P η s t) ∧ time P η s=(t : ℕ∞) := by
  classical
  have reached : ∃n,IsCompleted P (run P η s n) := ⟨t,done⟩
  have min := Nat.find_min' reached done
  have eq : Nat.find reached=t := by
    refine le_antisymm min (Nat.le_of_not_gt (fun h=>earlier _ h (Nat.find_spec reached)))
  refine ⟨?_,?_⟩
  · simp [complete,reached,eq]
  · unfold time
    refine le_antisymm (iInf_le_of_le t (iInf_le_of_le done le_rfl)) (le_iInf (fun j=>le_iInf (fun h=>?_)))
    exact ENat.natCast_le_natCast.mpr (Nat.le_of_not_gt (fun h0=>earlier _ h0 h))

theorem solution : NativeCommitFixedScaleOperation.Spec := by
  intro σ w j pc next R η c s floor room countFit wide whereAt whole restart source consumed count
  let d:=s.put cell (j+1)
  have term : ((Expr.load (.lit cell))+1).eval s.mem=j+1 := by
    change s.mem cell+1=j+1
    rw [count]
  have small : ((Expr.load (.lit cell))+1).small (cap σ) s.mem := by
    exact ⟨⟨room,Or.inr floor,count.symm ▸ (by omega : j<cap σ)⟩,by change 1<cap σ;omega⟩
  have eval : BEval (cap σ) increment s 1 d := by
    change BEval (cap σ) (.store (.lit cell) ((Expr.load (.lit cell))+1)) s 1 (s.put cell (j+1))
    rw [←term]
    exact .store room (Or.inr floor) small
  have roomCmd : increment.room := by dsimp [increment,Cmd.room,Expr.need];decide
  have left : At R pc (increment.emit.code pc) := by
    intro i hi
    have exact := whole i (by simp [code];omega)
    simpa [code,List.getElem?_append_left hi] using exact
  have jumpAt : R[pc+increment.emit.size]?=some (.jmp next) := by
    have len := lengthCode increment.emit pc
    have bound : increment.emit.size < (code pc next).length := by simp [code,len]
    have exact := whole increment.emit.size bound
    rw [code,List.getElem?_append_right (by omega),len,Nat.sub_self] at exact
    exact exact
  obtain ⟨a,ab,endA,matchA,earlyA,spaceA⟩:=native_command_link increment roomCmd σ w wide s d 1 eval R η pc c
    whereAt left source
  have timeA : a ≤ increment.emit.size+2 := by simpa using ab
  let u:=run R η c a
  let out:={u with pc:=next}
  have leave : run R η c (a+1)=out := by
    rw [consecutive]
    change step R η u=out
    simp [step,u,endA,jumpAt,out]
  have endInput : u.input=[] := matchA.input.trans consumed
  have endOutput : u.output=c.output := matchA.output.trans source.output.symm
  have final : IsCompleted R (run R η c (a+1)) := by
    rw [leave]
    exact ⟨⟨0,restart⟩,endInput⟩
  have earlier (i : ℕ) (before : i<a+1) : ¬IsCompleted R (run R η c i) := by
    by_cases small : i<a
    · exact (earlyA i small).2.2
    · have eq : i=a := by omega
      subst i
      rintro ⟨⟨r,val⟩,_⟩
      rw [endA,jumpAt] at val
      exact Instr.noConfusion (Option.some.inj val)
  obtain ⟨complete_,actual⟩:=firstComplete R η c (a+1) final earlier
  refine ⟨a+1,by unfold allowance;omega,?_,final,complete_,actual,?_,?_,?_,?_,earlier,?_⟩
  · rw [leave]
  · rw [leave]
    exact (matchA.mem cell (Or.inr floor)).trans (by simp [d,NatState.put])
  · rw [leave]
    exact endInput
  · rw [leave]
    exact endOutput
  · intro l address outside
    rw [leave]
    apply BitVec.eq_of_toNat_eq
    exact (matchA.mem l address).trans ((by simp [d,NatState.put,Function.update_of_ne outside] :
      d.mem l=s.mem l).trans (source.mem l address).symm)
  · intro i bound
    by_cases fit : i≤a
    · have h:=spaceA i fit
      exact ⟨h.1,h.2.trans (add_le_add_right (ENat.natCast_le_natCast.mpr (by unfold allowance;omega)) _)⟩
    · have eq : i=a+1 := by omega
      rw [eq,leave]
      obtain ⟨coin,peak⟩:=spaceA a le_rfl
      exact ⟨coin,peak.trans (add_le_add_right (ENat.natCast_le_natCast.mpr (by unfold allowance;omega)) _)⟩
