-- Prove2me | Theorems.hex_31.hex_c1.Thm_QuantumKtSoI_desc_runSafe
-- name    : QuantumKtSoI.desc_runSafe
-- status  : Proved
-- author  : @fl-39
-- created : 2026-12-01T16:31:34.507981+00:00
-- url     : https://prove2.me/theorems/31c1644b-a3b0-59b0-96d4-871bac7701d2
-- title:
--   Reachable runtime safety for every compiled description machine
-- statement:
--   For every admissible family of glue routines $G$ (`GlueRoutines.Admissible`) and every description $e \in E$, the compiled multi-tape quantum Turing machine $M(e)$ (`e.machine G`) satisfies `RunSafe (e.machine G)`:
--
--   $$\forall G,\; \operatorname{Admissible}(G) \implies \forall e \in E,\; \operatorname{RunSafe}(M(e)).$$
--
--   In particular, $M(e)$ is gate-safe (so the record law holds for $M(e)$), has distinct classical input and output tapes, preserves the read-only input tape, keeps both I/O heads within $[0, s]$ after $s$ steps, and maintains an output tape carrying $\vdash$ at cell $0$, only $\{0, 1, \#\}$ elsewhere, and blanks outside $[0, s]$ (hence any output has length at most $s$ and satisfies `OutputShaped`).
--
--   This theorem is shared directly by the proofs of sequencing (Lemma 3.9) and majority repetition (Lemma 3.10).
--
--   **Formalization Note** Stated over `Definitions.Def_QuantumKtSoI_Desc` and `Definitions.Def_QuantumKtSoI_RunSafe` inside `namespace QuantumKtSoI`.
-- source:
--   Myrisiotis, Failure of Symmetry of Information for Quantum Computations (STOC 2027 submission, held version sha256 6616571c...), Section 3 (pp. 24-28), Lemmas 3.9 and 3.10

import Mathlib
import Definitions.hex_1e.hex_e3.Def_QuantumKtSoI_Desc
import Definitions.hex_1c.hex_fc.Def_QuantumKtSoI_RunSafe

open Classical

namespace QuantumKtSoI

theorem desc_runSafe (G : GlueRoutines) (hG : G.Admissible) (e : Desc) :
    RunSafe (e.machine G) := by sorry

end QuantumKtSoI
