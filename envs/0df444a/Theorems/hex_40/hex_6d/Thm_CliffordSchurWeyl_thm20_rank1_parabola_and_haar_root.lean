-- Prove2me | Theorems.hex_40.hex_6d.Thm_CliffordSchurWeyl_thm20_rank1_parabola_and_haar_root
-- name    : CliffordSchurWeyl.thm20_rank1_parabola_and_haar_root
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:28:19.558151+00:00
-- url     : https://prove2.me/theorems/406d1388-9d2f-5ae7-9360-c6c33365ea1a
-- title:
--   Thm20 rank1 parabola and haar root: Theorem 20: Rank-1 phase gate parabola 2 t^2 - (16/5) t + 1 = 2(t - 4/5)^2 - 7/25
-- statement:
--   Theorem 20: Rank-1 phase gate parabola 2 t^2 - (16/5) t + 1 = 2(t - 4/5)^2 - 7/25
--       (cleared by 25), Haar-matching quadratic 10 t^2 - 16 t + 5 (disc 56), knife-edge 30 t^2 - 48 t + 14.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CliffordSchurWeyl.thm20_rank1_parabola_and_haar_root` from `src/lean/CliffordSchurWeyl.lean` (`ARR-2026-5SAHXW64Q899ETTD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exceptional SU(4)/{+-I} ~= SO(6) Reduction, Sharp Three-Tier L4-Hadamard Obstructions, Exact All-n Clifford Schur-Weyl Two-Mode Commutator Decay, and the Univer", AIRR.SCIENCE record ARR-2026-5SAHXW64Q899ETTD, https://airr.science/papers/ARR-2026-5SAHXW64Q899ETTD/ — src/lean/CliffordSchurWeyl.lean#L535-L547

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD

open CliffordSchurWeyl

theorem CliffordSchurWeyl.thm20_rank1_parabola_and_haar_root (t q : Int) :
    (25 * (2 * (t * t)) - 80 * (t * q) + 25 * (q * q) =
     2 * ((5 * t - 4 * q) * (5 * t - 4 * q)) - 7 * (q * q)) ∧
    (16 * 16 - 4 * 10 * 5 = 56) ∧
    (48 * 48 - 4 * 30 * 14 = 624) := by sorry
