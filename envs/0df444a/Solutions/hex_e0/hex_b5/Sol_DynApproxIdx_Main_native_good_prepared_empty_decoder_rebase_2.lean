-- Prove2me | solution 2 for DynApproxIdx.Main.native_good_prepared_empty_decoder_rebase
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-16T14:39:48.207789+00:00
-- url     : https://prove2.me/submissions/087caeb9-a458-4c20-860b-196068d013fe

import Definitions.hex_1a.hex_e5.Def_DynApproxIdx_Main_NativeGoodPreparedEmptyDecoderRebase
import Theorems.hex_75.hex_ed.Thm_DynApproxIdx_Main_native_good_prepared_decoder_rebase

set_option autoImplicit false

namespace DynApproxIdx.Main
open NativeGoodPreparedEmptyDecoderRebase NativeGoodPreparedDecoderRebase
open NativeParseLevelsNoLetter NativeEditFringes DualPatchFringes

/-- `NativeGoodPreparedEmptyDecoderRebase.Spec` from the general rebase theorem at `L = []`. -/
theorem emptyDecoderRebase_proof :
    NativeGoodPreparedEmptyDecoderRebase.Spec := by
  intro ops arenas D H top U rows xs dones decs names state L' id char hImage hEmpty hprefix hnamed
  have hcanonical : ∀ x, x ∈ ([] : List ParseSymbol) → names 0 x = ([] : List ParseSymbol).idxOf x := by
    intro x hx
    simp at hx
  have hcovered : ∀ t, t ∈ xs 0 → ∀ q,
      NativeGoodPreparedDecoderRebase.Uses q (SignatureArena.encode t) → decs 0 q ∈ ([] : List ParseSymbol) := by
    intro t ht q hq
    rw [hEmpty] at ht
    simp at ht
  exact native_good_prepared_decoder_rebase ops arenas D H top U rows xs dones decs names state
    [] L' id char hImage (by simpa using hprefix) hcanonical hcovered hnamed

end DynApproxIdx.Main

/-- Top-level mirror for `/verify`. -/
theorem solution : DynApproxIdx.Main.NativeGoodPreparedEmptyDecoderRebase.Spec :=
  DynApproxIdx.Main.emptyDecoderRebase_proof
