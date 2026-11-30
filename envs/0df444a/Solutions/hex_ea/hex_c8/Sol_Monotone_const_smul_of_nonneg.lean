-- Prove2me | solution 1 for Monotone.const_smul_of_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T13:16:39.286437+00:00
-- url     : https://prove2.me/submissions/ee792c7a-95dc-48ca-a353-143c1c8e82a9

import Mathlib

set_option autoImplicit false

theorem solution {ι α M : Type*} [Preorder ι] [Preorder α] [Preorder M]
    [Zero α] [SMul α M] [PosSMulMono α M] {f : ι → M} (hf : Monotone f) {c : α} (hc : 0 ≤ c) :
    Monotone fun i ↦ c • f i := by
  intro a b h
  exact smul_le_smul_of_nonneg_left (hf h) hc
