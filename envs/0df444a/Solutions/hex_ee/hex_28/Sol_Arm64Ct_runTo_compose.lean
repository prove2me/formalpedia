-- Prove2me | solution 1 for Arm64Ct.runTo_compose
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:41:38.192087+00:00
-- url     : https://prove2.me/submissions/5356bfb9-6233-4dce-9604-63090832cfa3

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

section
section
/-! # Part A of the Arm64Ct proof library: steps, runs, traces, low equivalence. -/

namespace Arm64Ct.PartA

open Arm64 Arm64Ct

/-! ## 1. Steps, runs and traces -/

theorem step_running {prog : Program} {s t : State} (h : Step prog s t) :
    s.status = .Running := by
  cases h <;> assumption

theorem runTo_compose {prog : Program} {stopIn stopOut : State → Prop} {t u v : State}
    {a b : List Effect} (h1 : RunTo prog stopIn t u a)
    (hne : ∀ w, ¬ stopIn w → w.status = .Running → ¬ stopOut w)
    (h2 : RunTo prog stopOut u v b) : RunTo prog stopOut t v (a ++ b) := by
  induction h1 with
  | here _ => exact h2
  | step hc hs _ ih =>
    rw [List.append_assoc]
    exact .step (hne _ hc (step_running hs)) hs (ih h2)

/-! ## 2. Low equivalence -/

end Arm64Ct.PartA

end
end

section
section
namespace Arm64Ct.DevA

theorem runTo_compose_dev : type_of% @Arm64Ct.PartA.runTo_compose := @Arm64Ct.PartA.runTo_compose

end Arm64Ct.DevA

end
end

section
open Arm64Ct

open Arm64 Arm64Ct

theorem solution {prog : Program} {stopIn stopOut : State → Prop} {t u v : State}
    {a b : List Effect} (h1 : RunTo prog stopIn t u a)
    (hne : ∀ w, ¬ stopIn w → w.status = .Running → ¬ stopOut w)
    (h2 : RunTo prog stopOut u v b) : RunTo prog stopOut t v (a ++ b) := by
  apply Arm64Ct.DevA.runTo_compose_dev <;> assumption

end
