-- Prove2me | solution 1 for DynApproxIdx.Main.native_edit_layer_bankframe_window_data
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T18:54:25.076045+00:00
-- url     : https://prove2.me/submissions/943e28ad-e135-43d8-bf5f-e2910830c35b

import Definitions.hex_9b.hex_d9.Def_DynApproxIdx_Main_NativeEditLayerBankFrameWindowData

open DynApproxIdx.Main
open DynBrooks TemporarySideJournal FixedScaleController DirectoryParseRepair DualPatchFringes
open NativeExecuteEditLayer NativePatchWindowLoad NativeEditLayerBankFrameWindowData

theorem solution : NativeEditLayerBankFrameWindowData.Spec := by
  intro w p c u htable hwindow hframe
  rcases hframe with ⟨_, _, _, hmem⟩
  have keep (i : ℕ) (hi : 128 ≤ i) (ho : i ≠ limitField .old) (hn : i ≠ limitField .new) :
      (TemporarySideJournal.observe u).mem i = (TemporarySideJournal.observe c).mem i := by
    change (u.mem i).toNat = (c.mem i).toNat
    exact congrArg BitVec.toNat (hmem i (Or.inr hi) (by simpa [limitField] using ho)
      (by simpa [limitField] using hn))
  rcases hwindow with ⟨hD, hH, hU, hpass, hcut, hremove, hlength, hold, hnew, hrow⟩
  refine ⟨(keep _ (by decide) (by decide) (by decide)).trans hD,
    (keep _ (by decide) (by decide) (by decide)).trans hH,
    (keep _ (by decide) (by decide) (by decide)).trans hU,
    (keep _ (by decide) (by decide) (by decide)).trans hpass,
    (keep _ (by decide) (by decide) (by decide)).trans hcut,
    (keep _ (by decide) (by decide) (by decide)).trans hremove,
    (keep _ (by decide) (by decide) (by decide)).trans hlength,
    (keep _ (by decide) (by decide) (by decide)).trans hold,
    (keep _ (by decide) (by decide) (by decide)).trans hnew, ?_⟩
  intro i
  have haddr : 128 ≤ FixedScaleController.rowAddress p.current.table p.current.pass + ↑i := by
    simp [FixedScaleController.rowAddress]
    omega
  have hneqOld : FixedScaleController.rowAddress p.current.table p.current.pass + ↑i ≠ limitField .old := by
    simp [FixedScaleController.rowAddress, limitField]
    omega
  have hneqNew : FixedScaleController.rowAddress p.current.table p.current.pass + ↑i ≠ limitField .new := by
    simp [FixedScaleController.rowAddress, limitField]
    omega
  exact (keep _ haddr hneqOld hneqNew).trans (hrow i)
