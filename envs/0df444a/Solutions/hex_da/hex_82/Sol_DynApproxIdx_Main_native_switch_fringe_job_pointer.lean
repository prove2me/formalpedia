-- Prove2me | solution 1 for DynApproxIdx.Main.native_switch_fringe_job_pointer
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:56:36.464433+00:00
-- url     : https://prove2.me/submissions/8a309aea-e572-4c2d-b47a-96b95cd2f26b

import Definitions.hex_54.hex_1a.Def_DynApproxIdx_Main_NativeFringeArmPointer
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main RangeTree.RAM NativeFringeArmPointer
open RangeTree.RAM.Expr (reg)

theorem solution : NativeFringeArmPointer.Spec := by
  intro σ w start pc back P ω c fit wide pointer here entry
  let s:=TemporarySideJournal.observe c
  let d:=s.put 62 (dst back start)
  have ex : BEval (cap σ) (move back) s 1 d := by
    have old : s.mem 62=src back start := pointer
    cases back with
    | false =>
      change BEval _ (.set 62 (reg 62+8)) s 1 (s.put 62 (start+8))
      change s.mem 62=start at old
      rw [←old];exact .set ⟨⟨Or.inl (by decide),by omega⟩,by change 8<cap σ;omega⟩
    | true =>
      change BEval _ (.set 62 (reg 62-8)) s 1 (s.put 62 start)
      change s.mem 62=start+8 at old
      rw [show start=s.mem 62-8 by omega];exact .set ⟨⟨Or.inl (by decide),old.trans_lt fit⟩,by change 8<cap σ;omega⟩
  have room : (move back).room := by cases back <;> (change 62<64 ∧ 64+max 3 (max 1 (2+1)) ≤ 128;decide)
  obtain ⟨k,kt,point,link,inside,peak⟩:=
    native_command_link (move back) room σ w wide s d 1 ex P ω pc c entry here ⟨fun _ _=>rfl,rfl,rfl⟩
  exact ⟨k,by simpa using kt,point,(link.mem _ (.inl (by decide))).trans (by simp [d,NatState.put]),
    fun i hi other=>BitVec.eq_of_toNat_eq ((link.mem i hi).trans (by simp [d,s,NatState.put,TemporarySideJournal.observe,Function.update_of_ne other])),
    link.input,link.output,fun j hj=>(inside j hj).2.2,peak⟩
