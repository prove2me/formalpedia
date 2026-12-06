-- Prove2me | Theorems.hex_38.hex_05.Thm_PvsNP_NativeLiteralLoader_correct_native_literal_specialization
-- name    : PvsNP.NativeLiteralLoader.correct_native_literal_specialization
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T07:06:33.552586+00:00
-- url     : https://prove2.me/theorems/3805f9c2-f37a-5127-b12c-2ad10d30d817
-- title:
--   Exact native literal loading and recovery from the transition table
-- statement:
--   Let a native multitape descriptor have at least one work tape. Prefix its transition table by the literal loader. After one tick per literal bit and one silent handoff, every further step agrees with the original worker started with the literal on its first work tape. The raw input head is still at its initial position at handoff. The loader uses the existing tapes and adds no output. Separately, the parser recovers the literal even if arbitrary rows follow the whole generated table.
-- source:
--   Native multitape descriptors and the recorded power-of-two schedule.

import Definitions.hex_e0.hex_8c.Def_PvsNP_NativeLiteralLoader

set_option autoImplicit false

open Turing.MultiTapeTM.Universal PvsNP.NativeLiteralLoader

theorem PvsNP.NativeLiteralLoader.correct_native_literal_specialization (worker : Desc) (positive : 0 < worker.tapes) (literal input : List Bool) :
    (∀ extra : ℕ,
      (stepOut (specialize worker literal) (input.map Bool.toNat))^[extra+(literal.length+1)]
        (init (specialize worker literal), []) =
      (stepOut worker (input.map Bool.toNat))^[extra] (loaded worker worker.q₀ literal, [])) ∧
    (∀ suffix : List (Key × Act), readLiteral ((specialize worker literal).table ++ suffix) = some literal) := by sorry
