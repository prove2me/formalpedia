-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_edit_letter_start
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T01:27:55.610664+00:00
-- url     : https://prove2.me/submissions/1205d7ad-de67-4593-b83f-495ab156dd08

import Definitions.hex_e2.hex_e1.Def_DynApproxIdx_Main_NativeGoodEditLetterStart
import Theorems.hex_d3.hex_26.Thm_DynApproxIdx_Main_native_rejected_live_edit_ready

open DynApproxIdx.Main
open RangeTree.RAM NativeLetterIngress NativeRawBaseEdit NativeRejectedLive
open NativeGoodEditIngress NativeGoodEditLetterStart NativeRejectedHardQuery NativeFallbackEditFrame
open NativeRunRejectedEdit
open DualPatchFringes
open NativeEnterRejectedMode (width middle descriptor scratch)
open FixedScaleController (header directory)

theorem solution : NativeGoodEditLetterStart.Spec := by
  intro R U inv B top i t L old T e s hgood valid radixFit roomBound reserve
    s' sTag sPos sRaw oldPtr newPtr
  have hLive : NativeRejectedLive.Live R U inv B top t L old T s' := by
    simpa [GoodLive, s'] using hgood.2
  have hready := native_rejected_live_edit_ready R U inv B top i t L old T e s'
    hLive valid radixFit roomBound reserve sTag sPos sRaw
  let a := s'.put 48 inv
  let b := a.put 47 (width U)
  let c := b.put 58 (middle U)
  let u := c.put 59 (descriptor U)
  have u48 : u.mem 48 = inv := by simp [u, c, b, a, NatState.put]
  have u47 : u.mem 47 = width U := by simp [u, c, b, a, NatState.put]
  have u58 : u.mem 58 = middle U := by simp [u, c, b, a, NatState.put]
  have u59 : u.mem 59 = descriptor U := by simp [u, c, b, a, NatState.put]
  have uframe : ∀ j, j ∉ 63 :: editRegisters → u.mem j = s'.mem j := by
    intro j hj
    have hregs : j ∉ editRegisters := by
      intro hm
      apply hj
      simp [hm]
    simp [editRegisters] at hregs
    simp [u, c, b, a, NatState.put, Function.update_of_ne hregs.1,
      Function.update_of_ne hregs.2.1, Function.update_of_ne hregs.2.2.1,
      Function.update_of_ne hregs.2.2.2]
  have hsetup := hready.setup u u48 u47 u58 u59 uframe
  have hlarge : inv + 3*U + 28 < R := by
    simpa [NativeEnterRejectedMode.scratch] using hLive.scale.2.2
  have hU : 256 ≤ U := hLive.scale.1
  have hdesc : 69*U+22 ≤ inv := by
    simpa [NativeEnterRejectedMode.descriptor] using hLive.scale.2.1
  have hinv : inv < R := by omega
  have hwidth : 68*U < R := by omega
  have hmiddle : 69*U+8 < R := by omega
  have hdescriptor : 69*U+16 < R := by omega
  have hflag : flagCell < R := by norm_num [flagCell, header]; omega
  have hflagHeap : 128 ≤ flagCell := by norm_num [flagCell, header]
  have hone : BEval R (.store (.lit flagCell) 1) s 1 s' := by
    change BEval R (.store (.lit flagCell) 1) s 1 (s.put flagCell 1)
    exact .store hflag (.inr hflagHeap) (by change 1 < R; omega)
  have htwo : BEval R (.set 48 (.lit inv)) s' 1 a :=
    .set (by change inv < R; exact hinv)
  have hthree : BEval R (.set 47 (.lit (width U))) a 1 b :=
    .set (by change 68*U < R; exact hwidth)
  have hfour : BEval R (.set 58 (.lit (middle U))) b 1 c :=
    .set (by change 69*U+8 < R; exact hmiddle)
  have hfive : BEval R (.set 59 (.lit (descriptor U))) c 1 u :=
    .set (by change 69*U+16 < R; exact hdescriptor)
  have oldFrame : u.mem oldMiddle = s'.mem oldMiddle :=
    uframe oldMiddle (by decide)
  have newFrame : u.mem newMiddle = s'.mem newMiddle :=
    uframe newMiddle (by decide)
  have raisedOld : s'.mem oldMiddle = s.mem oldMiddle := by
    simp [s', NatState.put, Function.update_of_ne (by decide : oldMiddle ≠ flagCell)]
  have raisedNew : s'.mem newMiddle = s.mem newMiddle := by
    simp [s', NatState.put, Function.update_of_ne (by decide : newMiddle ≠ flagCell)]
  have pointer : NativeStartEditDirectory.middle e (middle U) (middle U) = middle U := by
    cases e <;> rfl
  refine ⟨u, ?_, hsetup, ?_, ?_, pointer⟩
  · change BEval R (NativeGoodEditIngressProgram.program U inv) s 5 u
    exact Executes.seq hone (Executes.seq htwo (Executes.seq hthree (Executes.seq hfour hfive)))
  · calc
      u.mem oldMiddle = s'.mem oldMiddle := oldFrame
      _ = s.mem oldMiddle := raisedOld
      _ = middle U := oldPtr
  · calc
      u.mem newMiddle = s'.mem newMiddle := newFrame
      _ = s.mem newMiddle := raisedNew
      _ = middle U := newPtr
