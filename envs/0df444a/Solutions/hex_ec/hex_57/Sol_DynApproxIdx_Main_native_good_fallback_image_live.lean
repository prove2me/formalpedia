-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_fallback_image_live
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T02:34:09.526472+00:00
-- url     : https://prove2.me/submissions/b828a463-9e0c-40a9-8de8-449169cadffa

import Definitions.hex_59.hex_11.Def_DynApproxIdx_Main_NativeGoodFallbackImageLive
import Theorems.hex_93.hex_16.Thm_DynApproxIdx_Main_native_good_live_from_fallback_image

open DynApproxIdx.Main
open DynBrooks RangeTree.RAM
open FixedScaleController (observe header)
open NativeRejectedHardQuery (flagCell)
open NativeGoodFallbackImage NativeGoodFallbackImageLive NativeGoodLiveFromFallbackImage
open NativeFallbackLedger NativeGoodEditIngress

theorem solution (sc M X E N C : ℕ) :
    NativeGoodFallbackImageLive.Spec sc M X E N C := by
  intro w es ts coins c nonempty imageAt
  let raised : ℕ → BitVec w := Function.update c.mem flagCell 1
  have flagClear : (observe c).mem flagCell = 0 := by
    simpa [NativeGoodFallbackImage.image, observe, flagCell,
      NativeRejectedHardQuery.flagCell] using imageAt.1
  have fallback : FallbackAt sc M X E N C es.length ts raised := by
    have h := imageAt.2.2 nonempty
    simpa [NativeGoodFallbackImage.image, raised] using h
  have wpos : 0 < w := by
    by_contra hn
    have hz : w = 0 := by omega
    subst w
    rcases fallback with ⟨U, inv, B, top, t, L, old, live, hn, hL, hroom,
      hB, hM, htop, hcells, hgrowth, hedit, hquery⟩
    have hflag := live.flag
    simp [raised, flagCell, NativeRejectedHardQuery.flagCell] at hflag
  have agree : ∀j,128 ≤ j → j≠header+2 →
      ((observe c).put flagCell 1).mem j = (raised j).toNat := by
    intro j lower counter
    change Function.update (fun i => (c.mem i).toNat) flagCell 1 j =
      (Function.update c.mem flagCell (1 : BitVec w) j).toNat
    by_cases h : j=flagCell
    · subst j
      simp only [Function.update]
      have hlt : 1 < 2^w := Nat.one_lt_two_pow (by omega)
      exact (Nat.mod_eq_of_lt hlt).symm
    · simp [Function.update, h]
  obtain ⟨U, inv, B, top, t, L, old, goodLive⟩ :=
    native_good_live_from_fallback_image w sc M X E N C es.length ts raised
      (observe c) fallback flagClear agree
  exact ⟨U, inv, B, top, t, L, old, goodLive⟩
