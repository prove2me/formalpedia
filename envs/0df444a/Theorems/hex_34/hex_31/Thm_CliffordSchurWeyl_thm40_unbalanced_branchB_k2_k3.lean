-- Prove2me | Theorems.hex_34.hex_31.Thm_CliffordSchurWeyl_thm40_unbalanced_branchB_k2_k3
-- name    : CliffordSchurWeyl.thm40_unbalanced_branchB_k2_k3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:29:25.387189+00:00
-- url     : https://prove2.me/theorems/34312ca2-5f32-5d6f-a526-f76ef45c3f7e
-- title:
--   Thm40 unbalanced branch B k2 k3: Theorem 40: Unbalanced |P|=2, |M|=4 Branch B, k = 2 and k = 3:
-- statement:
--   Theorem 40: Unbalanced |P|=2, |M|=4 Branch B, k = 2 and k = 3:
--       exact cleared SOS reductions and concave interval factorizations (>= 19/49 and >= 3/8).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CliffordSchurWeyl.thm40_unbalanced_branchB_k2_k3` from `src/lean/CliffordSchurWeyl.lean` (`ARR-2026-5SAHXW64Q899ETTD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exceptional SU(4)/{+-I} ~= SO(6) Reduction, Sharp Three-Tier L4-Hadamard Obstructions, Exact All-n Clifford Schur-Weyl Two-Mode Commutator Decay, and the Univer", AIRR.SCIENCE record ARR-2026-5SAHXW64Q899ETTD, https://airr.science/papers/ARR-2026-5SAHXW64Q899ETTD/ — src/lean/CliffordSchurWeyl.lean#L1051-L1178

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD

open CliffordSchurWeyl

theorem CliffordSchurWeyl.thm40_unbalanced_branchB_k2_k3 (p q S x : Int) :
    (2 * (4 * (p * p) + S * S + 4 * (x * x) - 2 * ((2 * p - S) * (2 * p - S)) +
          4 * ((2 * q - 2 * p - S - x) * (2 * q - 2 * p - S - x))) =
     (4 * x - 4 * q + 4 * p + 2 * S) * (4 * x - 4 * q + 4 * p + 2 * S) +
     2 * ((S - 4 * q + 8 * p) * (S - 4 * q + 8 * p)) +
     8 * (-15 * (p * p) + 12 * (p * q) - 2 * (q * q))) ∧
    (49 * (-15 * (p * p) + 12 * (p * q) - 2 * (q * q)) - 19 * (q * q) =
     (3 * q - 7 * p) * (105 * p - 39 * q)) ∧
    (4 * (6 * (p * p) + S * S + 6 * ((2 * q - 2 * p - S) * (2 * q - 2 * p - S)) -
          3 * ((2 * p - S) * (2 * p - S))) - 9 * (q * q) =
     (4 * S - 12 * q + 18 * p) * (4 * S - 12 * q + 18 * p) +
     3 * ((q - 2 * p) * (42 * p - 19 * q))) ∧
    (19 * 8 > 3 * 49 ∧ 19 * 13 < 6 * 42 ∧ 39 * 5 < 2 * 105) := by sorry
