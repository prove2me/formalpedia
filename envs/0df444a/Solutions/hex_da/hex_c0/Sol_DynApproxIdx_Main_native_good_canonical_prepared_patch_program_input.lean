-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_canonical_prepared_patch_program_input
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T14:33:32.842233+00:00
-- url     : https://prove2.me/submissions/4aa9ab0e-6da3-41ab-ba9b-02c3b3de2715

import Definitions.hex_f3.hex_4c.Def_DynApproxIdx_Main_NativeGoodCanonicalPreparedPatchProgramInput
import Theorems.hex_0e.hex_97.Thm_DynApproxIdx_Main_native_good_canonical_installed_window
import Theorems.hex_e3.hex_70.Thm_DynApproxIdx_Main_native_good_canonical_prepared_patch_input

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodCanonicalPreparedPatchProgramInput
open DynApproxIdx.Main.NativeGoodCanonicalInstalledWindow
open DynApproxIdx.Main.NativeGoodCanonicalPreparedPatchInput
open DynApproxIdx.Main.NativeGoodCanonicalEditStartPrepared
open DynApproxIdx.Main.NativeLetterIngress
open DynApproxIdx.Main.NativeStartEditDirectory
open DynApproxIdx.Main.NativeMeasuredSplice
open DynApproxIdx.Main.FixedScaleController (PassRow)
open DynApproxIdx.Main.RangeTree.RAM

theorem solution : NativeGoodCanonicalPreparedPatchProgramInput.Spec := by
  intro ops ts L parseNames e i mid parseU R B top wb row rb t T s u d words L'
    hparse hmid hR hsep hsum hzero prepared window
  have installed := native_good_canonical_installed_window ops ts L parseNames e i mid parseU R B
    top wb row rb t T s u d words L' hparse hmid hR hsep hsum hzero prepared window
  rcases installed with ⟨bo, bn, d', hloc, heval, hptrOld, hptrNew, window', hframe⟩
  refine ⟨bo, bn, d', hloc, heval, hptrOld, hptrNew, window', hframe, ?_⟩
  intro op a D j H parseTop U levelRow x done dec name before after hbefore hafter layout
  exact native_good_canonical_prepared_patch_input ops ts L parseNames e i bo bn u d' L'
    window' op a D j H parseTop U levelRow x done dec name before after hbefore hafter layout
