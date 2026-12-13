-- Prove2me | solution 1 for Arm64Ct.runTo_stop
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:41:13.634875+00:00
-- url     : https://prove2.me/submissions/d580eb29-92d5-4775-a3b0-79b1fc645e4c

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

section
section
/-! # Part A of the Arm64Ct proof library: steps, runs, traces, low equivalence. -/

namespace Arm64Ct.PartA

open Arm64 Arm64Ct

/-! ## 1. Steps, runs and traces -/

theorem runTo_stop {prog : Program} {stop : State → Prop} {s v : State} {tr : List Effect}
    (h : RunTo prog stop s v tr) : stop v := by
  induction h with
  | here h => exact h
  | step _ _ _ ih => exact ih

/-! ## 2. Low equivalence -/

end Arm64Ct.PartA

end
end

section
section
namespace Arm64Ct.DevA

theorem runTo_stop_dev : type_of% @Arm64Ct.PartA.runTo_stop := @Arm64Ct.PartA.runTo_stop

end Arm64Ct.DevA

end
end

section
open Arm64Ct

open Arm64 Arm64Ct

theorem solution {prog : Program} {stop : State → Prop} {s v : State} {tr : List Effect}
    (h : RunTo prog stop s v tr) : stop v := by
  apply Arm64Ct.DevA.runTo_stop_dev <;> assumption

end
