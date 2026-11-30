-- Prove2me | Theorems.hex_31.hex_15.Thm_O3_GuardedTrialMachine_runFuel_traceExact
-- name    : O3.GuardedTrialMachine.runFuel_traceExact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:21:26.184981+00:00
-- url     : https://prove2.me/theorems/3115c172-5374-5fb5-9f97-556ac0fa5a83
-- title:
--   Guarded Trial Machine: run Fuel trace Exact
-- statement:
--   The Guarded Trial Machine construction uses the run Fuel trace Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Oracle.lean#L154-L175
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Oracle.lean#L154-L175

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_e0.hex_87.Def_O3_Oracle
set_option autoImplicit true
open O3

theorem O3.GuardedTrialMachine.runFuel_traceExact {d : ℕ}
    (machine : GuardedTrialMachine d) (oracle : PairOracle d)
    {fuel : ℕ} {state : machine.State} {history : OracleTrace d}
    (hhistory : TraceExact oracle history) {report : TrialReport d}
    (hrun : machine.runFuel oracle fuel state history = some report) :
    TraceExact oracle report.observations := by sorry
