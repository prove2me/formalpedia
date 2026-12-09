-- Prove2me | solution 1 for CirculantCompanionCore.qcn2_mod6_chain2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:42:41.405172+00:00
-- url     : https://prove2.me/submissions/df199740-4472-4160-a591-17929b93d8a2

import Definitions.hex_15.hex_ef.Def_CirculantCompanionSNFCore_8K59M6

open CirculantCompanionCore

theorem solution (e : Nat) :
    2 ^ (e + 2) ∣ 2 ^ (e + 3) := by
  refine ⟨2, ?_⟩
  have h : e + 3 = (e + 2) + 1 := by omega
  rw [h, Nat.pow_succ]
