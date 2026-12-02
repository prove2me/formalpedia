-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.NNRealLtAddRightV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T15:09:54.991417+00:00
-- url     : https://prove2.me/submissions/2e1f3202-4ba6-4d6e-80cc-397e1a694eb0

import Mathlib.Data.NNReal.Basic
set_option autoImplicit false

theorem solution (s t : NNReal) (h : 0 < t) : s < s + t := by
  exact lt_add_of_pos_right s h
