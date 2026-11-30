-- Prove2me | Theorems.hex_26.hex_50.Thm_O3_runAnchor_traceExact
-- name    : O3.runAnchor_traceExact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:19:10.912922+00:00
-- url     : https://prove2.me/theorems/26504ae6-d608-4936-af68-b595502da14d
-- title:
--   O3: run Anchor trace Exact
-- statement:
--   Successful execution records only exact oracle observations.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Anchor.lean#L233-L257
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Anchor.lean#L233-L257

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_15.hex_ca.Def_O3_Anchor
set_option autoImplicit true
open O3

theorem O3.runAnchor_traceExact {d : ℕ} (oracle : PairOracle d) (cfg : AnchorConfig d)
    {fuel start : ℕ} {history : OracleTrace d} {result : AnchorResult d}
    (hhistory : TraceExact oracle history)
    (hrun : runAnchor oracle cfg fuel start history = some result) :
    TraceExact oracle result.observations := by sorry
