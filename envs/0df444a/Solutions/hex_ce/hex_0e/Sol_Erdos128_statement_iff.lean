-- Prove2me | solution 1 for Erdos128.statement_iff
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:47:42.036195+00:00
-- url     : https://prove2.me/submissions/69672cc4-8a6f-489d-b2e2-3e0ecc67a35b

import Mathlib
import Definitions.hex_b5.hex_5f.Def_E128_Basic

open Erdos128
open SimpleGraph
theorem solution :
    Statement ↔ ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      DenseOnHalves G → ¬ G.CliqueFree 3 := Iff.rfl
