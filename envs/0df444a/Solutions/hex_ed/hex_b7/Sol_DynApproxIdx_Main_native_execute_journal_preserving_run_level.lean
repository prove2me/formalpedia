-- Prove2me | solution 1 for DynApproxIdx.Main.native_execute_journal_preserving_run_level
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:14:23.757009+00:00
-- url     : https://prove2.me/submissions/8edfe32c-403e-44b6-9c5b-6591625c9a1b

import Definitions.hex_0c.hex_bf.Def_DynApproxIdx_Main_NativeWordRunFringeLayer
import Theorems.hex_bf.hex_e8.Thm_DynApproxIdx_Main_native_preserve_journal_across_substring_run_layer
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main RangeTree.RAM TemporarySideJournal NativeFringeLayerController NativeFragmentEndpoint SubstringFringeView NativeWordRunFringeLayer
set_option maxHeartbeats 3200000
set_option maxRecDepth 15000

private theorem observed {w : ℕ} (s : Config w) : Matches (observe s) (view s) := by
  refine ⟨?_,rfl,rfl⟩
  intro i hi;rfl

private theorem quiet {i : ℕ} (hi:128 ≤ i) : i∉NativeFringeLayerWidthStep.touched := by
  have regs : ∀j∈NativeFringeLayerWidthStep.touched,j<64 := by decide
  intro h;have r:=regs i h;omega

theorem solution : NativeWordRunFringeLayer.Spec := by
  intro σ w wb pc j P ω s ready wide here entry
  let u:=observe s
  have outLow : 128 ≤ j.out := by
    have valid:=ready.2.2.2.2.2.2.1.1
    have hlo := valid.1
    have hout := valid.2.1
    omega
  obtain ⟨n,words,z,d,L,t,left,right,nt,tr,result,r60,r23,r63,di,doo,regs,frame⟩:=
    native_preserve_journal_across_substring_run_layer.1 (cap σ) wb j u ready
  obtain ⟨_,wt,_,out,widths,ln,c1,c2,tokens,growth,ordinal,stop,_⟩:=result
  obtain ⟨k,kt,point,link,inside,progress⟩:=native_command_link _ native_preserve_journal_across_substring_run_layer.2 σ w wide u d n tr P ω pc s entry here (observed s)
  let q:=run P ω s k
  have time : k ≤ budget j := kt.trans (Nat.mul_le_mul_left _ (by omega))
  have high (i : ℕ) (lo:128 ≤ i) : (q.mem i).toNat=z.mem i := (link.mem i (.inr lo)).trans (regs i (by omega))
  have coord1 : (q.mem (j.out+1)).toNat=j.next.first := (high _ (by omega)).trans c1
  have coord2 : (q.mem (j.out+2)).toNat=j.next.stop := (high _ (by omega)).trans c2
  have reg (i : ℕ) (lo:i<64) (h:d.mem i=u.mem i) : q.mem i=s.mem i := BitVec.eq_of_toNat_eq ((link.mem i (.inl lo)).trans h)
  refine ⟨k,words,z,L,t,left,right,time,wt,point,out,widths,ln,fun i a b=>(link.mem i a).trans (regs i b),coord1,coord2,
    tokens,growth,ordinal,stop,reg 60 (by decide) r60,reg 23 (by decide) r23,reg 63 (by decide) r63,
    link.input.trans di,link.output.trans doo,?_,fun i hi=>(inside i hi).2.2,?_⟩
  · intro i lo slot scratch out heap dst header width
    exact BitVec.eq_of_toNat_eq ((link.mem i (.inr lo)).trans (frame i slot (quiet lo) scratch out heap dst header width))
  · intro i hi
    exact ⟨(progress i hi).1,(progress i hi).2.trans (add_le_add le_rfl (by exact_mod_cast hi))⟩
