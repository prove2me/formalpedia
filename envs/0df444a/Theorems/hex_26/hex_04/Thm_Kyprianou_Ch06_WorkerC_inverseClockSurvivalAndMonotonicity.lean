-- Prove2me | Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
-- name    : Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T22:38:16.942556+00:00
-- url     : https://prove2.me/theorems/26049a25-864f-54da-a112-8a3bc01b1014
-- title:
--   Strict inverse monotonicity and exact equivalence between survival and finite inverse
-- statement:
--   Strict inverse monotonicity and exact equivalence between survival and finite inverse
-- source:
--   Kyprianou (2006), Chapter 6, Theorems 6.7–6.10 and Corollary 6.11

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
open scoped NNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity
    {Ω : Type} (L : NNReal → Ω → NNReal) (w : Ω) :
    Monotone (fun s => inverseLocalTime L s w) ∧
    ∀ s : NNReal, (s : WithTop NNReal) <
      sSup ((fun t : NNReal => (L t w : WithTop NNReal)) '' Set.univ) ↔
      inverseLocalTime L s w ≠ ⊤ := by
  sorry
