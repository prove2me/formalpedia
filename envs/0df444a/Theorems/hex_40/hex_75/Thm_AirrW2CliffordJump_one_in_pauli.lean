-- Prove2me | Theorems.hex_40.hex_75.Thm_AirrW2CliffordJump_one_in_pauli
-- name    : AirrW2CliffordJump.one_in_pauli
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-18T18:43:35.571534+00:00
-- url     : https://prove2.me/theorems/40756516-3e44-55d9-bf25-3a9327a8547d
-- title:
--   Identity Matrix Membership $I_{2^n} \in \mathcal{P}_n$
-- statement:
--   For every $n \in \mathbb{N}$, the $2^n \times 2^n$ identity matrix lies in the $n$-qubit Pauli group $\mathcal{P}_n$.
--
--   **Formalization Note** Proved base milestone from AIRR.SCIENCE record [`ARR-2026-4Z1A3S8MS68DYT0X`](https://airr.science/papers/ARR-2026-4Z1A3S8MS68DYT0X/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE record ARR-2026-4Z1A3S8MS68DYT0X, https://airr.science/papers/ARR-2026-4Z1A3S8MS68DYT0X/

import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Definitions.hex_29.hex_9c.Def_AirrW2CliffordJump

open Matrix
open AirrW2CliffordJump

theorem AirrW2CliffordJump.one_in_pauli (n : ℕ) : IsPauli n (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by sorry
