-- Prove2me | solution 1 for CirculantCompanionCore.qcn2_even_chain
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:42:07.869479+00:00
-- url     : https://prove2.me/submissions/eb6fa12f-8518-4781-9dd9-6ec4e9e70676

import Definitions.hex_15.hex_ef.Def_CirculantCompanionSNFCore_8K59M6

open CirculantCompanionCore

theorem solution (e : Nat) :
    2 ^ e ∣ 2 ^ (e + 3) := by
  refine ⟨2 ^ 3, ?_⟩
  rw [Nat.pow_add]
