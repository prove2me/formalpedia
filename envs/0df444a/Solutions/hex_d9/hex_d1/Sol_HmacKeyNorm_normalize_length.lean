-- Prove2me | solution 1 for HmacKeyNorm.normalize_length
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-17T19:42:24.220218+00:00
-- url     : https://prove2.me/submissions/9ae992d8-af8b-444c-bc6c-1f907d41601b

import Mathlib
import Definitions.hex_cf.hex_50.Def_HmacKeyNorm

open HmacKeyNorm

theorem solution {α : Type} (H : List α → List α) (B L : Nat) (z : α)
    (hH : ∀ m, (H m).length = L) (hLB : L ≤ B) (K : List α) :
    (HmacKeyNorm.normalize H B z K).length = B := by
  unfold HmacKeyNorm.normalize
  by_cases h : B < K.length
  · simp [h, hH]; omega
  · simp [h]; omega
