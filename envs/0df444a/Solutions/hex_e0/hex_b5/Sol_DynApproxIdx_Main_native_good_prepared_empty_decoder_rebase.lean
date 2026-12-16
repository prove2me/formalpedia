-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_empty_decoder_rebase
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-16T14:13:49.63149+00:00
-- url     : https://prove2.me/submissions/8bc55f96-8618-4c72-b987-8d99501c8c1b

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
