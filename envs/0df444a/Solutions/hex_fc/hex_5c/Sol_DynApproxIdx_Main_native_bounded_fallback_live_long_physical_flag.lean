-- Prove2me | solution 1 for DynApproxIdx.Main.native_bounded_fallback_live_long_physical_flag
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T19:23:56.695305+00:00
-- url     : https://prove2.me/submissions/02ea7817-8d0e-478c-a9d4-7ea6b07f4f9c

import Definitions.hex_dd.hex_ca.Def_DynApproxIdx_Main_NativeBoundedFallbackLiveLongPhysicalFlag
import Theorems.hex_07.hex_b5.Thm_DynApproxIdx_Main_native_bounded_fallback_input_from_live
import Theorems.hex_00.hex_e9.Thm_DynApproxIdx_Main_native_streaming_long_fallback_physical_flag
open DynApproxIdx.Main
open DynApproxIdx.Main.NativeBoundedFallbackLiveLongPhysicalFlag
open DynApproxIdx.Main.NativeRejectedLive (Live)
open DynApproxIdx.Main.NativeBoundedFallbackQueryInput (cutoff)
open DynApproxIdx.Main.NativeStreamingLongFallbackPhysical (program)
open DynApproxIdx.Main.NativeEnterRejectedMode (pattern snapshot scratch)
open DynApproxIdx.Main.NativeFallbackEditFrame (base)
open DynApproxIdx.Main.RangeTree.RAM SignatureArena OrderedNameTable DynBrooks
set_option maxHeartbeats 1500000

theorem solution : NativeBoundedFallbackLiveLongPhysicalFlag.Spec := by
  intro σ bits U inv B top k t L old T P tail κ s u live topInv lenK letters pLen kFit rootFit
    uIn u0 u4 u5 u6 heap long wide R η pc c pcEq code start
  have inp : NativeBoundedFallbackQueryInput.Input (cap σ) base (pattern U inv)
      (snapshot U inv) (scratch U inv) (s.mem FixedScaleController.directory) inv k T.length κ P tail u :=
    native_bounded_fallback_input_from_live (cap σ) U inv B top k t L old T P tail κ s u
      live topInv lenK letters pLen kFit rootFit uIn u0 u4 u5 u6 heap
  have h := native_streaming_long_fallback_physical_flag
  exact h (σ:=σ) (w:=bits) (frame:=base) (a:=pattern U inv) (b:=snapshot U inv)
    (tmp:=scratch U inv) (root:=s.mem FixedScaleController.directory) (inv:=inv)
    (k:=k) (n:=T.length) (P:=P) (T:=T) (tail:=tail) (κ:=κ) (s:=u) inp rfl long wide R η pc c pcEq code start
