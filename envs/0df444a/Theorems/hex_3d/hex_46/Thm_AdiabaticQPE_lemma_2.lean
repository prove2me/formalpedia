-- Prove2me | Theorems.hex_3d.hex_46.Thm_AdiabaticQPE_lemma_2
-- name    : AdiabaticQPE.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:40:58.798626+00:00
-- url     : https://prove2.me/theorems/3d4653b3-be3b-5dec-9fce-2b82cc86d34b
-- title:
--   Lemma 2 — flat Denjoy–Carleman switch
-- statement:
--   For every $q>1$ there is a monotone function $F_q\in C^\infty([0,1])$ with
--   $$
--   F_q(u)=0\ (u\le 1/4),\qquad F_q(u)=1\ (u\ge3/4),\qquad F_q'(u)\ge0\qquad(25),
--   $$
--   constants $C_F,R_F>0$ with
--   $$
--   \|F_q^{(n)}\|_\infty\le C_FR_F^{\,n}M_n,\qquad n\ge1\qquad(26),
--   $$
--   and, for $f_q=F_q'$, constants $C_f,R_f>0$ with
--   $$
--   \|f_q^{(n)}\|_\infty\le C_fR_f^{\,n}M_n,\qquad n\ge0\qquad(27),
--   $$
--   where $M_n=n![\log(n+e)]^{qn}$ and the sup norms are over $[0,1]$.
--
--   This shows that admissible Denjoy–Carleman clocks exist: such an $F_q$ is flat at both ends of $[0,1]$ while its derivatives grow only like $n![\log n]^{qn}$, which is the non-quasianalytic regularity the superadiabatic estimate needs.
--
--   **Formalization Note** $F$ is a real function whose smoothness, derivatives and bounds are taken on $[0,1]$ (derivatives within $[0,1]$).
--
--   Differences from the source:
--   - encoding: $F_q\in C^\infty([0,1])$, $u\le1/4$, $u\ge3/4$ → $F:\mathbb R\to\mathbb R$ smooth on $[0,1]$ with derivatives within $[0,1]$, plateaus on $[0,1/4]$ and $[3/4,1]$; reason: the domain of $F_q$ is $[0,1]$; values outside it do not enter
-- source:
--   Schmidhuber and Lloyd, Adiabatic Quantum Phase Estimation, arXiv:2605.22770v1, Lemma 2, p. 8

import Mathlib
import Definitions.hex_3a.hex_14.Def_AdiabaticQPE_Basic

open scoped ContDiff

namespace AdiabaticQPE

/-- **Lemma 2 (Flat Denjoy–Carleman switch)**, arXiv:2605.22770v1, p. 8, Eqs. (25)–(27).
For every `q > 1` there is a monotone `F ∈ C^∞([0, 1])` with `F = 0` on `[0, 1/4]`, `F = 1` on
`[3/4, 1]`, `F' ≥ 0`, constants `C_F, R_F > 0` with `‖F^{(n)}‖_∞ ≤ C_F R_F^n M_n` (`n ≥ 1`), and,
for `f = F'`, constants `C_f, R_f > 0` with `‖f^{(n)}‖_∞ ≤ C_f R_f^n M_n` (`n ≥ 0`).
Sup norms over `[0, 1]`; derivatives within `[0, 1]`. -/
theorem lemma_2 (q : ℝ) (hq : 1 < q) :
    ∃ F : ℝ → ℝ, ContDiffOn ℝ ∞ F (Set.Icc 0 1) ∧ MonotoneOn F (Set.Icc 0 1) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) (1 / 4), F u = 0) ∧
      (∀ u ∈ Set.Icc (3 / 4 : ℝ) 1, F u = 1) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ derivWithin F (Set.Icc 0 1) u) ∧
      (∃ CF RF : ℝ, 0 < CF ∧ 0 < RF ∧ ∀ n : ℕ, 1 ≤ n → ∀ u ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDerivWithin n F (Set.Icc 0 1) u| ≤ CF * RF ^ n * Mw q n) ∧
      (∃ Cf Rf : ℝ, 0 < Cf ∧ 0 < Rf ∧ ∀ n : ℕ, ∀ u ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDerivWithin n (derivWithin F (Set.Icc 0 1)) (Set.Icc 0 1) u| ≤ Cf * Rf ^ n * Mw q n) := by sorry

end AdiabaticQPE
