-- Prove2me | solution 1 for DynApproxIdx.Main.native_bounded_fallback_ledger_short_query
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T18:02:18.198241+00:00
-- url     : https://prove2.me/submissions/9fcad99c-825e-4c98-a021-0f4abecb58cd

import Definitions.hex_30.hex_4e.Def_DynApproxIdx_Main_NativeBoundedFallbackLedgerShortQuery
import Theorems.hex_b1.hex_51.Thm_DynApproxIdx_Main_native_fallback_ledger_query
import Theorems.hex_21.hex_6a.Thm_DynApproxIdx_Main_native_bounded_fallback_short_fits

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeBoundedFallbackLedgerShortQuery
open DynApproxIdx.Main.NativeFallbackQueryOperation (machineOf hardPc)
open DynApproxIdx.Main.FixedScaleDispatch (startPc endPc)
open DynApproxIdx.Main.NativeDirectFixedScaleInvariant (Image Invariant editHistory)
open DynApproxIdx.Main.NativeFallbackLedger (FallbackAt)
open DynApproxIdx.Main.NativeAssembleCoinFixedScale (Handoff)
open DynApproxIdx.Main.NativeAssembleFixedScale (RunHandler)

theorem solution : NativeBoundedFallbackLedgerShortQuery.Spec := by
  intro levels power goodEdit goodQuery k σ w sc M X E N C image η good space budget i κ P v u
    bounded short direct notGood inImage room inv fb handoff
  have fits : NativeFallbackImage.Fits sc w M N k σ i (.qry κ P) :=
    native_bounded_fallback_short_fits sc w M N k σ i (.qry κ P) bounded κ P rfl short
  exact native_fallback_ledger_query levels power goodEdit goodQuery k σ w sc M X E N C image η good
    space budget i κ P v u fits direct notGood inImage room inv fb handoff
