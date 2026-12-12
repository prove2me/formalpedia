-- Prove2me | Theorems.hex_30.hex_44.Thm_CliffordSchurWeyl_thm31_all_n_diagonal_nogo_lam1
-- name    : CliffordSchurWeyl.thm31_all_n_diagonal_nogo_lam1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:28:55.272117+00:00
-- url     : https://prove2.me/theorems/30441a51-6bff-5965-961a-aac22f8fd881
-- title:
--   Thm31 all n diagonal nogo lam1: Theorem 31: Universal all-n Diagonal No-Go for 1-layer commutator lam_n^(1)(D):
-- statement:
--   Theorem 31: Universal all-n Diagonal No-Go for 1-layer commutator lam_n^(1)(D):
--       for all d >= 8, (d - 3)(d^2 - 2d - 2) - d(d - 2) = d^3 - 6d^2 + 6d + 6 > 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CliffordSchurWeyl.thm31_all_n_diagonal_nogo_lam1` from `src/lean/CliffordSchurWeyl.lean` (`ARR-2026-5SAHXW64Q899ETTD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exceptional SU(4)/{+-I} ~= SO(6) Reduction, Sharp Three-Tier L4-Hadamard Obstructions, Exact All-n Clifford Schur-Weyl Two-Mode Commutator Decay, and the Univer", AIRR.SCIENCE record ARR-2026-5SAHXW64Q899ETTD, https://airr.science/papers/ARR-2026-5SAHXW64Q899ETTD/ — src/lean/CliffordSchurWeyl.lean#L733-L750

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD

open CliffordSchurWeyl

theorem CliffordSchurWeyl.thm31_all_n_diagonal_nogo_lam1 (d : Int) (hd : 8 ≤ d) :
    ((d - 3) * (d * d - 2 * d - 2) - d * (d - 2) = d * d * d - 6 * (d * d) + 6 * d + 6) ∧
    0 < d * d * d - 6 * (d * d) + 6 * d + 6 := by sorry
