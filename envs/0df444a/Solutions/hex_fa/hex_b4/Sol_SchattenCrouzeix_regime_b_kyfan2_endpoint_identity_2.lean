-- Prove2me | solution 2 for SchattenCrouzeix.regime_b_kyfan2_endpoint_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:47:23.236432+00:00
-- url     : https://prove2.me/submissions/ce6bc1a4-53bf-4eb8-8a8d-f1048b443be1

import Mathlib.Tactic
import Definitions.hex_3d.hex_bb.Def_SchattenCrouzeixCore_87XAZ9

open SchattenCrouzeix

theorem solution (r c : Int) :
    4 * (r * r) + (c * c) * (r * r) = (4 + c * c) * (r * r) := by ring
