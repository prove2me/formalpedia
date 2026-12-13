-- Prove2me | solution 1 for Arm64Ct.clean_append
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:44:35.074164+00:00
-- url     : https://prove2.me/submissions/a450cca0-795d-45cd-8159-997549334ba4

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

section
section
/-! # Part A of the Arm64Ct proof library: steps, runs, traces, low equivalence. -/

namespace Arm64Ct.PartA

open Arm64 Arm64Ct

/-! ## 1. Steps, runs and traces -/

theorem clean_append {a b : List Effect} (ha : Clean a) (hb : Clean b) : Clean (a ++ b) := by
  intro e he
  rcases List.mem_append.1 he with h | h
  · exact ha e h
  · exact hb e h

/-! ## 2. Low equivalence -/

end Arm64Ct.PartA

end
end

section
section
namespace Arm64Ct.DevA

theorem clean_append_dev : type_of% @Arm64Ct.PartA.clean_append := @Arm64Ct.PartA.clean_append

end Arm64Ct.DevA

end
end

section
open Arm64Ct

open Arm64 Arm64Ct

theorem solution {a b : List Effect} (ha : Clean a) (hb : Clean b) : Clean (a ++ b) := by
  apply Arm64Ct.DevA.clean_append_dev <;> assumption

end
