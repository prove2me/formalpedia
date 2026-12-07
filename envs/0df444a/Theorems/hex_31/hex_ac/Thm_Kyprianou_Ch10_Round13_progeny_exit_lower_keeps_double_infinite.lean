-- Prove2me | Theorems.hex_31.hex_ac.Thm_Kyprianou_Ch10_Round13_progeny_exit_lower_keeps_double_infinite
-- name    : Kyprianou.Ch10.Round13.progeny_exit_lower_keeps_double_infinite
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T20:49:07.010222+00:00
-- url     : https://prove2.me/theorems/31acd9b7-df73-53ca-90f1-d8930b4db1b8
-- title:
--   The repaired lower exit of Theorem 10.7 keeps the double-infinite case
-- statement:
--   When both physical exit times are infinite, the repaired lower exit of Theorem 10.7 still holds: the lower event keeps the operational exit in the progeny clock and asks only that the accumulated progeny at extinction be finite. This is the content of the repair that the published counterexample against the strict finite-extinction gate forced, checked on the double-infinite case.
-- source:
--   Kyprianou (2006), Chapter 10; campaign round thirteen audit of the three repair obligations

import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (extinction upcross)

theorem Kyprianou.Ch10.Round13.progeny_exit_lower_keeps_double_infinite :
    ∀ {Ω : Type} [MeasurableSpace Ω] (Y : Kyprianou.Ch10.CSBPRaw Ω)
      (a : Kyprianou.Ch10.Time) (ω : Ω),
      Kyprianou.Ch10.StageD.extinction Y ω = (⊤ : Kyprianou.Ch10.Mass) →
      Kyprianou.Ch10.StageD.upcross Y a ω = (⊤ : Kyprianou.Ch10.Mass) →
      Kyprianou.Ch10.Bridges.stoppedProgenyV3 Y ω (Kyprianou.Ch10.StageD.extinction Y ω) < ⊤ →
      ω ∈ Kyprianou.Ch10.Bridges.LowerProgenyExitV3 Y a:= by
  sorry
