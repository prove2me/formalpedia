-- Prove2me | solution 2 for KSumFreeDilatesSharp.conjD_case0_strict_11_108_gap_all_subcases
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:24:43.174396+00:00
-- url     : https://prove2.me/submissions/71d612f7-4c3a-4d84-a5b9-59c55e2b98f1

import Mathlib
import Definitions.hex_82.hex_54.Def_KSumFreeDilatesSharp_956TRP

open KSumFreeDilatesSharp

theorem solution
    (D a b muP x1 x2 x3 z : Int)
    (_hD : 0 < D) (ha : D ≤ 9 * a) (hb : 9 * b ≤ 2 * D + 3 * a) :
    -- Subcase 0a: 2*b <= 3*a => 21*muP <= 2*D (and 108*muP <= 11*D)
    ((2 * b ≤ 3 * a → muP ≤ b - a → 21 * muP ≤ 2 * D ∧ 108 * muP ≤ 11 * D)) ∧
    -- Subcase 0b: 3*a <= 2*b <= 4*a => 4*muP <= 2*b - a => 108*muP <= 11*D
    ((3 * x1 + z ≤ 2 * b - 3 * a →
      3 * muP - b ≤ 3 * x1 →
      muP - (2 * a - b) ≤ z →
      4 * muP ≤ 2 * b - a ∧ 108 * muP ≤ 11 * D)) ∧
    -- Subcase 0c: 2*a <= b => 4*muP <= 2*b - a => 108*muP <= 11*D
    ((muP = x1 + x2 + x3 →
      3 * x1 + muP + x3 ≤ 2 * b - 3 * a →
      3 * x2 ≤ 6 * a - 2 * b →
      x3 ≤ b - 2 * a →
      4 * muP ≤ 2 * b - a ∧ 108 * muP ≤ 11 * D)) := by
  omega
