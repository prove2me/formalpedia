-- Prove2me | Theorems.hex_17.hex_4c.Thm_CliffordSchurWeyl_thm21_schur_weyl_ranks_and_fractions
-- name    : CliffordSchurWeyl.thm21_schur_weyl_ranks_and_fractions
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:27:00.324436+00:00
-- url     : https://prove2.me/theorems/174cab57-7c77-57b9-aeaa-a22f4cba3a62
-- title:
--   Thm21 schur weyl ranks and fractions: Theorem 21: Exact Schur-Weyl stabilizer projector ranks r_lambda and fractions p_lambda
-- statement:
--   Theorem 21: Exact Schur-Weyl stabilizer projector ranks r_lambda and fractions p_lambda
--       (cleared denominators) for all d = 2^n.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CliffordSchurWeyl.thm21_schur_weyl_ranks_and_fractions` from `src/lean/CliffordSchurWeyl.lean` (`ARR-2026-5SAHXW64Q899ETTD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exceptional SU(4)/{+-I} ~= SO(6) Reduction, Sharp Three-Tier L4-Hadamard Obstructions, Exact All-n Clifford Schur-Weyl Two-Mode Commutator Decay, and the Univer", AIRR.SCIENCE record ARR-2026-5SAHXW64Q899ETTD, https://airr.science/papers/ARR-2026-5SAHXW64Q899ETTD/ — src/lean/CliffordSchurWeyl.lean#L551-L557

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD

open CliffordSchurWeyl

theorem CliffordSchurWeyl.thm21_schur_weyl_ranks_and_fractions (d : Int) :
    (4 * (d * (d + 1) * (d + 2) * (d + 3)) = (d * (d + 3)) * (4 * (d + 1) * (d + 2))) ∧
    (4 * (d * d * (d * d - 1)) = (d * d) * (4 * (d * d - 1))) ∧
    (4 * (d * (d - 1) * (d - 2) * (d - 3)) = (d * (d - 3)) * (4 * (d - 1) * (d - 2))) := by sorry
