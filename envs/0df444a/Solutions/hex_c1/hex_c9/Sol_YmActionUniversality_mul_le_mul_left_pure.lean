-- Prove2me | solution 1 for YmActionUniversality.mul_le_mul_left_pure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:47:21.827753+00:00
-- url     : https://prove2.me/submissions/297996fd-ae9a-47b7-8711-c959862ed5eb

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH

open YmActionUniversality

theorem solution (k : Nat) {a b : Nat} (h : a ≤ b) : k * a ≤ k * b := Nat.mul_le_mul_left k h
