-- Prove2me | Theorems.hex_00.hex_df.Thm_P04_QueryTraceNecessity
-- name    : P04_QueryTraceNecessity
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T21:25:23.969434+00:00
-- url     : https://prove2.me/theorems/00df9db6-6280-5e5e-960c-e5e8495abdf2
-- title:
--   A deterministic decision tree queries every sensitive address on the baseline run
-- statement:
--   Fix any finite deterministic Boolean query tree and any baseline input s : Nat → Bool. Every input agreeing with s at all addresses on the baseline trace gives the same output. If another input agrees with s away from an address a but gives a different output, the baseline trace contains a. Consequently, for any list of addresses each admitting such a change, every listed address occurs on the same baseline trace, even when the alternative inputs differ from one address to another.
-- source:
--   P04 deterministic query witness: TraceNecessity.traceAgreement, necessaryAddress and allSensitiveAddresses.

import Definitions.hex_e2.hex_1a.Def_P04_QueryTraceNecessityModel

theorem P04_QueryTraceNecessity : TraceNecessity.Statement := by sorry
