-- Prove2me | solution 1 for DynApproxIdx.Main.native_bound_substring_packet_volume
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:20:40.448458+00:00
-- url     : https://prove2.me/submissions/fd40af31-96fe-47cf-aaa4-4976b90b7ef0

import Definitions.hex_52.hex_c9.Def_DynApproxIdx_Main_NativeFringePacketBudget
open DynBrooks DynApproxIdx.Main RangeTree.RAM NumericParsePass NativeSubstringCompression NativeSubstringPassInput NativeSubstringArmExecution NativeSubstringJobPair
open NativeFringeLayerController NativeHalfFringeDispatch NativeJointFringePartition NativeSubstringLayerSplit OrderedNameTable SubstringFringeView NativeFringePacketBudget
set_option maxHeartbeats 3200000
set_option maxRecDepth 15000

private def volume (a : Arm) := a.left.length+a.right.length+a.l.toList.length+a.r.toList.length

private theorem packetCount (name : ParseSymbol → ℕ) (e : Option FragmentRow) : (packet name e).toList.length=e.toList.length := by
  cases e <;> rfl

private theorem jobCount (a : Invocation) (s : Shape a) : a.job.n=volume a.arm := by
  obtain ⟨l,r,el,er⟩:=s
  have left := l.length_eq
  have right := r.length_eq
  simp only [Job.n,Plan.items,blocks,units,List.length_append,List.length_map,el,er,packetCount,volume]
  omega

private theorem endCount (e : Option FragmentRow) : e.toList.length ≤ 1 := by cases e <;> simp

private theorem frameCount (op : FragmentPass) (word : List ParseSymbol) (v : View) (lp rp : ℕ) (w : Work)
    (agree : w.matches (tasks op word v lp rp)) (sh : w.all Shape) : Work.total w ≤ v.fringe+2 := by
  unfold tasks at agree
  dsimp only at agree
  split at agree
  · cases w with
    | one _ => contradiction
    | two b =>
      obtain ⟨sl,sr⟩:=sh
      have hl := jobCount b.left sl
      have hr := jobCount b.right sr
      obtain ⟨el,er⟩:=agree
      rw [el] at hl
      rw [er] at hr
      simp only [volume,List.length_nil,Option.toList_none] at hl hr
      have l := endCount (fragmentCut op (layerSlice word v.first v.stop)).left
      have r := endCount (fragmentCut op (layerSlice word v.first v.stop)).right
      simp only [Work.total,Batch.n,View.fringe]
      omega
  · cases w with
    | two _ => contradiction
    | one a =>
      have q := jobCount a sh
      rw [show a.arm=_ from agree] at q
      simp only [volume] at q
      have l := endCount (fragmentCut op (layerSlice word v.first v.stop)).left
      have r := endCount (fragmentCut op (layerSlice word v.first v.stop)).right
      simp only [Work.total,View.fringe]
      omega

private theorem exactCosts (w : Work) : (Work.req w).length=Work.total w ∧
    namespaceSize w=OrderedNameTable.count w.first.job.t+Work.total w := by
  cases w <;> simp [Work.req,Work.total,Work.first,ids,Job.n,Job.N,namespaceSize,Batch.n,Batch.N]

private theorem supportSum (x n : ℕ) : (∑ i ∈ Finset.range n,(x+2*i+2))=n*(x+n+1) := by
  induction n with
  | zero=>simp
  | succ n ih=>rw [Finset.sum_range_succ,ih];ring

theorem solution : NativeFringePacketBudget.Spec := by
  refine ⟨?_,?_,?_,?_⟩
  · intro R s a ok
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,l,r,_,_,el,er,_⟩:=ok
    exact ⟨l,r,el,er⟩
  · intro R s a ok
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,l,r,_,_,el,er,_⟩:=ok
    exact ⟨l,r,el,er⟩
  · intro j job shape
    exact ⟨frameCount j.step j.word j.view j.lp j.rp j.work job shape,exactCosts j.work⟩
  · intro size used n growth bound
    have g (i : ℕ) (h:i ≤ n) : size i ≤ size 0+2*i := by
      induction i with
      | zero => simp
      | succ i ih => have a:=growth i (by omega);have b:=ih (by omega);omega
    have uni (i : ℕ) (hi:i∈Finset.range n) : used i ≤ size 0+2*i+2 := by
      have h:=Finset.mem_range.mp hi
      have a:=bound i h
      have b:=g i (by omega)
      omega
    calc
      _ ≤ ∑ i ∈ Finset.range n,(size 0+2*i+2) := Finset.sum_le_sum uni
      _ = n*(size 0+n+1) := supportSum (size 0) n
