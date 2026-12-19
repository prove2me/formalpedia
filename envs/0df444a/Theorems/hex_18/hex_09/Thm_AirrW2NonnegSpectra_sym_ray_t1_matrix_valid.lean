-- Prove2me | Theorems.hex_18.hex_09.Thm_AirrW2NonnegSpectra_sym_ray_t1_matrix_valid
-- name    : AirrW2NonnegSpectra.sym_ray_t1_matrix_valid
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-18T18:32:47.037078+00:00
-- url     : https://prove2.me/theorems/1809a596-6ef7-5c2e-a3f8-f4565c5ae8fd
-- title:
--   Explicit $5\times 5$ Symmetric Nonnegative Witness at $t = 1$
-- statement:
--   The block-diagonal matrix $2(J_3 - I_3) \oplus [[1/2, 5/2], [5/2, 1/2]]$ is symmetric nonnegative with trace $1$.
--
--   **Formalization Note** Proved base milestone from AIRR.SCIENCE record [`ARR-2026-0WWF1DB5KD98CRHC`](https://airr.science/papers/ARR-2026-0WWF1DB5KD98CRHC/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE record ARR-2026-0WWF1DB5KD98CRHC, https://airr.science/papers/ARR-2026-0WWF1DB5KD98CRHC/

import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_04.hex_2b.Def_AirrW2NonnegSpectra

open Matrix Polynomial Finset
open AirrW2NonnegSpectra

theorem AirrW2NonnegSpectra.sym_ray_t1_matrix_valid :
    IsSymNonnegMatrix witnessSymT1 ∧ witnessSymT1.trace = 1 := by sorry
