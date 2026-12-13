-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_global_dictionary_floor
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T06:36:26.579572+00:00
-- url     : https://prove2.me/submissions/0de1d392-d0bd-4d9c-a314-b602d05a93fe

import Definitions.hex_3d.hex_13.Def_DynApproxIdx_Main_NativeGoodPreparedGlobalDictionaryFloor
import Theorems.hex_bb.hex_70.Thm_DynApproxIdx_Main_native_transport_signature_reachable_records
import Definitions.hex_3d.hex_13.Def_DynApproxIdx_Main_NativeGoodPreparedGlobalDictionaryFloor
import Theorems.hex_bb.hex_70.Thm_DynApproxIdx_Main_native_transport_signature_reachable_records

open DynApproxIdx.Main
open DynBrooks TemporarySideJournal FixedScaleController DirectoryParseRepair NativePrepareEditPatchBuffers
open NativeNumericFormation NativeMeasuredSplice OrderedNameTable DualPatchFringes
open SignatureArena SignatureProvenance NativeSignatureReachabilityTransport
open NativeGoodPreparedGlobalDictionaryFloor NativePatchWindowLoad RangeTree.RAM

theorem solution : NativeGoodPreparedGlobalDictionaryFloor.Spec := by
  intro R B top U s d op i bo bn x dec name before after width side dictionary hU htop hPlaced hFloor hbo hbn hResult
  rcases hResult with ⟨_, _, _, _, _, _, hmem⟩
  cases dictionary with
  | none =>
      simpa [SignatureProvenance.optional] using (show ∀ p ∈ (∅ : Finset ℕ), 160 ≤ p from by simp)
  | some tree =>
      have hTree : SignatureArena.placed B R top s.mem (s.mem (header + 9)) (SignatureArena.encode tree) := by
        simpa [SignatureArena.optionPlaced] using hPlaced
      have hRecordBound := (native_transport_signature_reachable_records.2.1
        B R top (s.mem (header + 9)) s.mem (SignatureArena.encode tree) hTree)
      have hRecordFrame : NativeSignatureReachabilityTransport.Frames s.mem
          (d.put 50 (d.mem (header + 9))).mem
          (SignatureProvenance.optional s (header + 9) (some tree)) := by
        intro p hp k hk
        have hpFloor := hFloor p hp
        have hpNode : p ∈ SignatureProvenance.roots s.mem (s.mem (header + 9)) (SignatureArena.encode tree) := by
          simpa [SignatureProvenance.optional] using hp
        have hpBound := hRecordBound p hpNode
        have hBelowScratch : p+k < DualPatchFringes.scratch U + 67 := by
          unfold DualPatchFringes.scratch
          omega
        have hBefore : p+k < bo-3 := by omega
        have hAfter : p+k < bn-3 := by omega
        have hne : p + k ≠ 50 := by omega
        have hKept : DualPatchFringes.kept U bo bn before.length after.length (p+k) := by
          refine ⟨by omega, Or.inr (by norm_num [DualPatchFringes.newSpan]; omega),
            Or.inl (by unfold DualPatchFringes.scratch; omega),
            Or.inl (by unfold DualPatchFringes.scratch; omega), ?_, ?_⟩
          · intro hActive
            dsimp [DualPatchFringes.active] at hActive
            omega
          · intro hActive
            dsimp [DualPatchFringes.active] at hActive
            omega
        have hSaved : p+k ≠ NativePatchWindowLoad.savedOrigin := by
          simp [NativePatchWindowLoad.savedOrigin]
          omega
        have hmem' := hmem (p+k) hKept hSaved
        simp [NatState.put, Function.update_of_ne hne] at hmem' ⊢
        exact hmem'
      have hRootKept : DualPatchFringes.kept U bo bn before.length after.length (header+9) := by
        have hRootScratch26 : header + 9 < DualPatchFringes.scratch U + 26 := by
          norm_num [FixedScaleController.header, DualPatchFringes.scratch]
          omega
        have hRootScratch58 : header + 9 < DualPatchFringes.scratch U + 58 := by
          norm_num [FixedScaleController.header, DualPatchFringes.scratch]
          omega
        refine ⟨by norm_num [FixedScaleController.header], Or.inl (by norm_num [FixedScaleController.header, DualPatchFringes.oldSpan]),
          Or.inl hRootScratch26, Or.inl hRootScratch58, ?_, ?_⟩
        · intro hActive
          dsimp [DualPatchFringes.active] at hActive
          have hRootBelow : header + 9 < DualPatchFringes.scratch U + 67 := by
            unfold DualPatchFringes.scratch
            norm_num [FixedScaleController.header]
            omega
          omega
        · intro hActive
          dsimp [DualPatchFringes.active] at hActive
          have hRootBelow : header + 9 < DualPatchFringes.scratch U + 67 := by
            unfold DualPatchFringes.scratch
            norm_num [FixedScaleController.header]
            omega
          omega
      have hRootSaved : header + 9 ≠ NativePatchWindowLoad.savedOrigin := by
        norm_num [FixedScaleController.header, NativePatchWindowLoad.savedOrigin]
      have hRootMem := hmem (header+9) hRootKept hRootSaved
      let d' := d.put 50 (d.mem (header+9))
      have hRootEq : d'.mem 50 = s.mem (header+9) := by
        dsimp [d']
        simp [NatState.put]
        exact hRootMem
      have hSame := (native_transport_signature_reachable_records.2.2
        B R top B top (header+9) 50 s d' (some tree) hPlaced le_rfl le_rfl hRootEq hRecordFrame).2
      intro p hp
      have hpOld : p ∈ SignatureProvenance.optional s (header+9) (some tree) := by
        simpa [d', hSame] using hp
      exact hFloor p hpOld
