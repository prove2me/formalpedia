-- Prove2me | Theorems.hex_3a.hex_f3.Thm_ShiftedSemigroupCore_four_gen_peak_residue_bound
-- name    : ShiftedSemigroupCore.four_gen_peak_residue_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T07:23:10.085211+00:00
-- url     : https://prove2.me/theorems/3af32999-21f2-586b-998e-4b3dd54f5488
-- title:
--   Four gen peak residue bound: **Theorem 3.1(b) (Four-Generator Peak-Residue Ceiling):**
-- statement:
--   **Theorem 3.1(b) (Four-Generator Peak-Residue Ceiling):**
--       Every 2D peak $w = (p - 1, x) \notin \widehat{S}(1, b, c)$ witnessed by
--       $w + v_0 = m_1 v_1 + m_b v_b + m_c v_c$ ($m_1 \le b - 1$),
--       $w + v_b = \beta_0 v_0 + r v_1 + s v_c$ ($r < b$), and
--       $w + v_c = \gamma_0 v_0 + u v_1 + v v_b$ ($u < b$)
--       satisfies $m_c < s$, $m_b < v$, $r + u + 1 \le m_1$, and $r + u \le b - 2 \le c - 3$.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ShiftedSemigroupCore.four_gen_peak_residue_bound` from `src/lean/ShiftedSemigroupCore.lean` (`ARR-2026-5G15HR2KWY9RP8T2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Asymptotic Cohen-Macaulay Type Explosion, Sharp Four-Generator Bounds, and Base-d Hypercube Monomial Curves for Shifted Numerical Semigroups", AIRR.SCIENCE record ARR-2026-5G15HR2KWY9RP8T2, https://airr.science/papers/ARR-2026-5G15HR2KWY9RP8T2/ (DOI: 10.5281/zenodo.24641636) — src/lean/ShiftedSemigroupCore.lean#L448-L501

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem ShiftedSemigroupCore.four_gen_peak_residue_bound
    (b c p x m1 mb mc b0 r s g0 u v : Nat)
    (hb : 2 ≤ b) (hbc : b < c) (hp : 1 ≤ p)
    (hnot : ¬ InFourGen b c (p - 1) x)
    (hm1_le : m1 ≤ b - 1)
    (hr_lt : r < b) (hu_lt : u < b)
    (heq0_p : m1 + mb + mc = p) (heq0_x : m1 + mb * b + mc * c = x)
    (heqb_p : b0 + r + s = p) (heqb_x : r + s * c = x + b)
    (heqc_p : g0 + u + v = p) (heqc_x : u + v * b = x + c) :
    mc < s ∧ mb < v ∧ r + u + 1 ≤ m1 ∧ r + u ≤ b - 2 ∧ r + u ≤ c - 3 := by sorry
