-- Prove2me | Theorems.hex_36.hex_53.Thm_P06_AndPortCrossingProjectionResult
-- name    : P06_AndPortCrossingProjectionResult
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T11:57:01.378395+00:00
-- url     : https://prove2.me/theorems/36532f66-6b2f-5632-ab51-bab188eda157
-- title:
--   Exact AND outputs across a cut observe the right endpoint string
-- statement:
--   Assume disjoint left and right vertex sets and select for each right-side vertex a crossing edge from the left side to that vertex. The encoding, after existential projection of all auxiliaries, is exactly the full bidirectional edge-AND relation for every input and output assignment. Fix the left inputs to one and allow arbitrary right inputs. The projection to the selected edge outputs is exactly equality with the right input bit string, and selected output ports are distinct. No CNF separator rectangle cover or treewidth bound is asserted.
-- source:
--   P06 general-CNF treewidth research candidate; exact port-projection bridge.

import Definitions.hex_60.hex_a1.Def_P06_AndPortCrossingEqualityProjection
open TreewidthEncoding

theorem P06_AndPortCrossingProjectionResult {V E : Type*} [DecidableEq V]
    (leftSide rightSide : Finset V)
    (source target : E → V)
    (encoded : (V → Bool) → (E → Bool) → Prop)
    (witness : {v // v ∈ rightSide} → E) :
    AndPortCrossingEqualityProjectionStatement leftSide rightSide
      source target encoded witness := by sorry
