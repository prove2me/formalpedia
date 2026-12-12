-- Prove2me | Theorems.hex_13.hex_19.Thm_CliffordSchurWeyl_thm15_unbalanced_k4_branch
-- name    : CliffordSchurWeyl.thm15_unbalanced_k4_branch
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:28:08.2648+00:00
-- url     : https://prove2.me/theorems/13198f59-53e5-5e36-988c-3e3af282c5c4
-- title:
--   Thm15 unbalanced k4 branch: Theorem 15: Unbalanced |P|=2, |M|=4 branch k=4 (p >= q/2): p^2 + (q-p)^2/2 >= 3/8 q^2
-- statement:
--   Theorem 15: Unbalanced |P|=2, |M|=4 branch k=4 (p >= q/2): p^2 + (q-p)^2/2 >= 3/8 q^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CliffordSchurWeyl.thm15_unbalanced_k4_branch` from `src/lean/CliffordSchurWeyl.lean` (`ARR-2026-5SAHXW64Q899ETTD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exceptional SU(4)/{+-I} ~= SO(6) Reduction, Sharp Three-Tier L4-Hadamard Obstructions, Exact All-n Clifford Schur-Weyl Two-Mode Commutator Decay, and the Univer", AIRR.SCIENCE record ARR-2026-5SAHXW64Q899ETTD, https://airr.science/papers/ARR-2026-5SAHXW64Q899ETTD/ — src/lean/CliffordSchurWeyl.lean#L477-L489

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD

open CliffordSchurWeyl

theorem CliffordSchurWeyl.thm15_unbalanced_k4_branch (p q : Int) (h2p : q ≤ 2 * p) (hq : 0 ≤ q) :
    3 * (q * q) ≤ 8 * (p * p) + 4 * ((q - p) * (q - p)) := by sorry
