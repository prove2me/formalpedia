-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_edit_ingress_program
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T23:41:50.680921+00:00
-- url     : https://prove2.me/submissions/a310a4a8-9cf2-4ac8-989c-16901a20f339

import Definitions.hex_b7.hex_a1.Def_DynApproxIdx_Main_NativeGoodEditIngressProgram
import Theorems.hex_d3.hex_26.Thm_DynApproxIdx_Main_native_rejected_live_edit_ready

open DynApproxIdx.Main
open RangeTree.RAM NativeLetterIngress NativeRawBaseEdit NativeRejectedLive
open NativeGoodEditIngress NativeGoodEditIngressProgram NativeRejectedHardQuery NativeFallbackEditFrame
open NativeRunRejectedEdit
open NativeEnterRejectedMode (width middle descriptor scratch)
open FixedScaleController (header directory)

theorem solution : NativeGoodEditIngressProgram.Spec := by
  intro R U inv B top i t L old T e s hgood valid radixFit roomBound reserve
    s' sTag sPos sRaw
  have hLive : NativeRejectedLive.Live R U inv B top t L old T s' := by
    simpa [GoodLive, s'] using hgood.2
  have hready := native_rejected_live_edit_ready R U inv B top i t L old T e s'
    hLive valid radixFit roomBound reserve sTag sPos sRaw
  let a := (s'.put 48 inv)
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
    simpa [scratch] using hLive.scale.2.2
  have hU : 256 ≤ U := hLive.scale.1
  have hdesc : 69*U+22 ≤ inv := by
    simpa [NativeEnterRejectedMode.descriptor] using hLive.scale.2.1
  have hinv : inv < R := by omega
  have hwidth : 68*U < R := by omega
  have hmiddle : 69*U+8 < R := by omega
  have hdescriptor : 69*U+16 < R := by omega
  have hR160 : 160 < R := by omega
  have hflag : flagCell < R := by
    norm_num [flagCell, header]
    omega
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
  refine ⟨u, ?_, hsetup⟩
  change BEval R
    (Cmd.seq (.store (.lit flagCell) 1)
      (Cmd.seq (.set 48 (.lit inv))
        (Cmd.seq (.set 47 (.lit (width U)))
          (Cmd.seq (.set 58 (.lit (middle U))) (.set 59 (.lit (descriptor U))))))) s 5 u
  exact Executes.seq hone (Executes.seq htwo (Executes.seq hthree (Executes.seq hfour hfive)))
