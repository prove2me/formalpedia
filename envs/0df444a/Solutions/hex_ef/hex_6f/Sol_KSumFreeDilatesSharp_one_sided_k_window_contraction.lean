-- Prove2me | solution 1 for KSumFreeDilatesSharp.one_sided_k_window_contraction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:19:03.036226+00:00
-- url     : https://prove2.me/submissions/c02a15d3-c5c6-4695-98b2-ba8bd53f2972

import Definitions.hex_82.hex_54.Def_KSumFreeDilatesSharp_956TRP

open KSumFreeDilatesSharp

theorem solution
    (k nA nA1 nA2 nA3 PA PA1 S3 Ck : Int)
    (hpart : nA = nA1 + nA2 + nA3)
    (hdisj : PA ≥ PA1 + S3)
    (hthm1 : S3 ≥ k * nA3 + nA - Ck)
    (hpig : k * nA2 ≤ nA - 1) :
    k * nA - PA ≤ (k * nA1 - PA1) + (Ck - 1) := by
  have h1 : k * nA = k * nA1 + k * nA2 + k * nA3 := by
    rw [hpart, Int.mul_add, Int.mul_add]
  omega
