-- Prove2me | solution 1 for DynApproxIdx.Main.native_edit_layer_origin_ready_stable
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T21:14:47.251337+00:00
-- url     : https://prove2.me/submissions/2c5d4dcf-5095-4876-83e3-331b05060271

import Definitions.hex_c9.hex_6b.Def_DynApproxIdx_Main_NativeEditLayerOriginReadyStable
import Theorems.hex_58.hex_09.Thm_DynApproxIdx_Main_native_dual_patch_fringe_stable
import Theorems.hex_95.hex_a7.Thm_DynApproxIdx_Main_native_edit_layer_bankframe_parent_ready_at

open DynApproxIdx.Main
open DynBrooks TemporarySideJournal FixedScaleController DirectoryParseRepair DualPatchFringes
open NativeExecuteEditLayer NativeExecuteEditLayerOrigin NativeEditDirectoryStepOrigin
open NativeEditLayerOriginReadyStable NativeEditLayerBankFrameParentReadyAt
open NativeEditDirectoryStep NativePermanentSideArguments NativeLazyParseSide
open NativePrepareEditPatchBuffers NativeExecutePatchPair NativeExecutePatchPairOrigin NativeAdvanceEditPatchHeader

theorem solution : NativeEditLayerOriginReadyStable.Spec := by
  intro w σ N base p W cache ω c hguard hpass hhalf hbank hfringe hhigh hdegree hword hprepare hfinish
  change Guard σ p.current.table p.current.pass p.current.layers p.current.row c ∧
    p.current.pass < p.current.layers ∧ p.current.row.half=halfMode p.op ∧
    (∀ d : Config w, (∀ i, 128 ≤ i → d.mem i = c.mem i) → d.coinPos = c.coinPos →
      BankReady σ p d ∧
      (∀ u : Config w, BankFrame p d u → ParentReadyAt σ p u) ∧
      (∀ (so sn wo wn root : ℕ) (L' L'' : List ParseSymbol) (u v : Config w),
        let b := p.relay so sn L' L''
        BankFrame p d u → Emitted p b wo wn root u v →
        PublishedDictionary σ p wo wn root u v →
        FinishReady σ N base (p.update wo wn) b W cache ω v))
  refine ⟨hguard, hpass, hhalf, ?_⟩
  intro d hstable hcoin
  have memNat (i : ℕ) (hi : 128 ≤ i) : (d.mem i).toNat=(c.mem i).toNat :=
    congrArg BitVec.toNat (hstable i hi)
  have observeEq (i : ℕ) (hi : 128 ≤ i) :
      (TemporarySideJournal.observe d).mem i=(TemporarySideJournal.observe c).mem i := by
    change (d.mem i).toNat=(c.mem i).toNat
    exact memNat i hi
  rcases hguard with ⟨hw, hD, hbound, h2j, h2H, hjcap, hHcap, hheadD, hheadH,
    hpassCell, hrow, hcursor, hmodeWidth⟩
  have guardD : Guard σ p.current.table p.current.pass p.current.layers p.current.row d := by
    refine ⟨hw, hD, hbound, h2j, h2H, hjcap, hHcap, ?_, ?_, ?_, ?_, hcursor, hmodeWidth⟩
    · calc (d.mem (header+4)).toNat = (c.mem (header+4)).toNat :=
        memNat _ (by simp [FixedScaleController.header])
      _ = p.current.table := hheadD
    · calc (d.mem (header+5)).toNat = (c.mem (header+5)).toNat :=
        memNat _ (by simp [FixedScaleController.header])
      _ = p.current.layers := hheadH
    · calc (d.mem passCell).toNat = (c.mem passCell).toNat :=
        memNat _ (by norm_num [passCell])
      _ = p.current.pass := hpassCell
    · intro hj
      intro i
      calc
        (TemporarySideJournal.observe d).mem (FixedScaleController.rowAddress p.current.table p.current.pass+i.val) =
            (TemporarySideJournal.observe c).mem (FixedScaleController.rowAddress p.current.table p.current.pass+i.val) :=
          observeEq _ (by simp [FixedScaleController.rowAddress]; omega)
        _ = p.current.row.words[i.val]! := hrow hj i
  rcases hbank with ⟨hR, hmode, h159, hbankBound, hU, hpassBound, hpatch, hheaderU,
    hpassValue, hwidth⟩
  have bankD : BankReady σ p d := by
    refine ⟨hR, hmode, h159, hbankBound, hU, hpassBound, ?_, ?_, ?_, hwidth⟩
    · calc (d.mem patchBase).toNat = (c.mem patchBase).toNat :=
        memNat patchBase (by norm_num [patchBase])
      _ = p.bank := hpatch
    · calc (d.mem (header+7)).toNat = (c.mem (header+7)).toNat :=
        memNat _ (by simp [FixedScaleController.header])
      _ = p.current.U := hheaderU
    · calc (d.mem passCell).toNat = (c.mem passCell).toNat :=
        memNat _ (by norm_num [passCell])
      _ = p.current.pass := hpassValue
  refine ⟨bankD, ?_, ?_⟩
  · intro u hframe
    have hfringeD := native_dual_patch_fringe_stable p c d hD hhigh hfringe
      (fun i hi => hstable i hi)
    exact native_edit_layer_bankframe_parent_ready_at σ p d u hD hhigh hfringeD
      hdegree hword (fun z hz => hprepare d hstable hcoin u hframe z hz) hframe
  · intro so sn wo wn root L' L'' u v b hb he hp
    exact hfinish d hstable hcoin u so sn wo wn root L' L'' v v hb he hp

