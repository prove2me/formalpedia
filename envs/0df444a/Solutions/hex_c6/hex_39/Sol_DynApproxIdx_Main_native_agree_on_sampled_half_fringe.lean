-- Prove2me | solution 1 for DynApproxIdx.Main.native_agree_on_sampled_half_fringe
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:09:15.308657+00:00
-- url     : https://prove2.me/submissions/a3a0d677-d5df-43a5-b712-efbaf969978f

import Definitions.hex_44.hex_34.Def_DynApproxIdx_Main_NativeHalfFringeViewAgreement
import Theorems.hex_47.hex_34.Thm_DynApproxIdx_Main_native_preserve_frontier_under_partition_agreement
open DynBrooks DynApproxIdx.Main NativeHalfFringeDispatch NativeFringeLayerController NativeFringePartitionAgreement
open NativeRealizeArmPartition NativeJointFringePartition NativeSubstringArmExecution NativeSubstringJobPair NativeSubstringCompression NativeSubstringLayerSplit SubstringFringeView NativeHalfFringeViewAgreement

theorem solution : NativeHalfFringeViewAgreement.Spec := by
  intro w C work jobs S ω coin match_ md room hx hy agree
  cases work with
  | one a =>
    cases jobs with
    | two=>contradiction
    | one p=>
      change a.arm=p at match_
      subst p
      let b:=chosenArm a C.planes C.perm C.temp ω coin
      change agrees b.partition S (input a.arm) at agree
      have mode : b.job.mode=.pairs := md
      have same : b.target=(a.arm.value (.half S)) := by
        change b.arm.value (NativeSubstringCompression.op b.job.mode b.partition)=_
        rw [mode]
        exact native_preserve_frontier_under_partition_agreement.2.2.2 _ _ _ agree
      change View.mk b.target 0 0 []=View.mk (a.arm.value (.half S)) 0 0 []
      rw [same]
  | two a =>
    cases jobs with
    | one=>contradiction
    | two x y p q=>
      obtain ⟨hl,hr⟩:=match_
      subst p;subst q
      let b:=Joint a C.planes C.perm C.temp ω coin
      have mode : b.left.job.mode=.pairs := md
      have rightMode : b.right.job.mode=.pairs := room.2.2.1.trans md
      change agrees b.left.partition S (input a.left.arm) ∧ agrees b.right.partition S (input a.right.arm) at agree
      have l : b.left.target=a.left.arm.value (.half S) := by
        change b.left.arm.value (NativeSubstringCompression.op b.left.job.mode b.left.partition)=_
        rw [mode];exact native_preserve_frontier_under_partition_agreement.2.2.2 _ _ _ agree.1
      have r : b.right.target=a.right.arm.value (.half S) := by
        change b.right.arm.value (NativeSubstringCompression.op b.right.job.mode b.right.partition)=_
        rw [rightMode];exact native_preserve_frontier_under_partition_agreement.2.2.2 _ _ _ agree.2
      change C.x=x at hx
      change C.y=y at hy
      change View.mk b.left.target C.x C.y b.right.target=View.mk (a.left.arm.value (.half S)) x y (a.right.arm.value (.half S))
      rw [l,r,hx,hy]
