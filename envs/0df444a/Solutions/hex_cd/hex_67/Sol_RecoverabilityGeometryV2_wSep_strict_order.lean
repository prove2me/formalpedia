-- Prove2me | solution 1 for RecoverabilityGeometryV2.wSep_strict_order
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:48:45.27522+00:00
-- url     : https://prove2.me/submissions/a16885eb-c64d-46ca-839e-a6aea0c0401c

import Definitions.hex_62.hex_63.Def_RecoverabilityGeometryV2_9A1BWQ

open RecoverabilityGeometryV2

theorem solution (i j k : Nat) (hij : i < j) (hjk : j < k) :
    wSep i j < wSep i k := by
  have hik : i < k := Nat.lt_trans hij hjk
  simp [wSep, hij, hik]
  omega
