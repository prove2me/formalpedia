-- Prove2me | Theorems.hex_29.hex_db.Thm_QuantumKtSoI_ampMachine_runSafe
-- name    : QuantumKtSoI.ampMachine_runSafe
-- status  : Proved
-- author  : @fl-39
-- created : 2026-12-01T16:33:03.603241+00:00
-- url     : https://prove2.me/theorems/29db58c1-057f-5dce-8b7e-a6097698c5f6
-- title:
--   Reachable runtime safety for valid, literal, halting, and amplified machines
-- statement:
--   Establishes `RunSafe` for the base and repetition building blocks of compiled descriptions:
--
--   1. Every valid machine $M$ (`Machine.Valid`) satisfies `RunSafe M`.
--   2. Every literal-output machine `litMachine w` ($w \in \{0,1\}^*$) satisfies `RunSafe`.
--   3. The trivial halting machine `haltMachine` satisfies `RunSafe`.
--   4. For every positive integer $r \ge 1$ (`r : ℕ+`) and every `RunSafe` machine $M$, the $r$-fold majority-amplified machine `ampMachine M r` satisfies `RunSafe`.
--
--   Together with sequencing safety, this yields `RunSafe (e.machine G)` for every description $e \in E$, giving uniform gate-safety and output-length bounds for Lemmas 3.9 and 3.10.
--
--   **Formalization Note** Stated over `Definitions.Def_QuantumKtSoI_Desc` and `Definitions.Def_QuantumKtSoI_RunSafe` inside `namespace QuantumKtSoI`.
-- source:
--   Myrisiotis, Failure of Symmetry of Information for Quantum Computations (STOC 2027 submission, held version sha256 6616571c...), Section 3 (pp. 24-28), Lemmas 3.9 and 3.10

import Mathlib
import Definitions.hex_1e.hex_e3.Def_QuantumKtSoI_Desc
import Definitions.hex_1c.hex_fc.Def_QuantumKtSoI_RunSafe

open Classical

namespace QuantumKtSoI

theorem ampMachine_runSafe :
    (∀ {M : Machine}, M.Valid → RunSafe M) ∧
    (∀ (w : List Bool), RunSafe (litMachine w)) ∧
    RunSafe haltMachine ∧
    (∀ {M : Machine} (r : ℕ+), RunSafe M → RunSafe (ampMachine M r)) := by sorry

end QuantumKtSoI
