-- Prove2me | Theorems.hex_18.hex_7f.Thm_HypergraphSreChasm_xorSum_xor
-- name    : HypergraphSreChasm.xorSum_xor
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:44:03.873828+00:00
-- url     : https://prove2.me/theorems/187f652a-33a8-524a-b2c5-02cda6d259d2
-- title:
--   Xor Sum xor (ARR-2026-598929A1BT8HBTXD)
-- statement:
--   Formalized theorem `HypergraphSreChasm.xorSum_xor` from **Extremal Stabilizer Rényi Entropy of Quantum Hypergraph States: Parity-Split Dickson Ceilings, Exact GL(n,2)-Orbit Classification Through n=7, Cubic Norm Saturation, and Random-Alternating Concentration** (`ARR-2026-598929A1BT8HBTXD`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/HypergraphSreChasm.lean` (`ARR-2026-598929A1BT8HBTXD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Extremal Stabilizer Rényi Entropy of Quantum Hypergraph States: Parity-Split Dickson Ceilings, Exact GL(n,2)-Orbit Classification Through n=7, Cubic Norm Satura", AIRR.SCIENCE record ARR-2026-598929A1BT8HBTXD, https://airr.science/papers/ARR-2026-598929A1BT8HBTXD/ — lean/HypergraphSreChasm.lean#L26-L34

import Definitions.hex_6b.hex_cd.Def_HypergraphSreChasm_8HBTXD

open HypergraphSreChasm

theorem HypergraphSreChasm.xorSum_xor {m : Nat} (f g : Fin m → Bool) :
    xorSum (fun i => xor (f i) (g i)) = xor (xorSum f) (xorSum g) := by sorry
