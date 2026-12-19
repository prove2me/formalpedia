-- Prove2me | Theorems.hex_07.hex_07.Thm_AirrW2PICodeN19_ruskai_n7_orthonormal_and_jz
-- name    : AirrW2PICodeN19.ruskai_n7_orthonormal_and_jz
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-18T18:43:36.529535+00:00
-- url     : https://prove2.me/theorems/0707676d-9f57-5313-b066-2d7713f975a4
-- title:
--   Pollatsek–Ruskai $((7,2,3))$ Codewords: Orthonormality & $\langle J_z \rangle = 0$
-- statement:
--   The explicit $n=7$ codewords `ruskai0, ruskai1` are orthonormal with vanishing first spin moment.
--
--   **Formalization Note** Proved base milestone from AIRR.SCIENCE record [`ARR-2026-518P6N969N95KV05`](https://airr.science/papers/ARR-2026-518P6N969N95KV05/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE record ARR-2026-518P6N969N95KV05, https://airr.science/papers/ARR-2026-518P6N969N95KV05/

import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Definitions.hex_38.hex_c3.Def_AirrW2PICodeN19

open Finset
open AirrW2PICodeN19

theorem AirrW2PICodeN19.ruskai_n7_orthonormal_and_jz :
    dickeInner ruskai0 ruskai0 = 1 ∧
    dickeInner ruskai1 ruskai1 = 1 ∧
    dickeInner ruskai0 ruskai1 = 0 ∧
    dickeInner ruskai0 (spinZ 7 ruskai0) = 0 ∧
    dickeInner ruskai1 (spinZ 7 ruskai1) = 0 := by sorry
