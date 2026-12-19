-- Prove2me | Theorems.hex_46.hex_10.Thm_PriorAgnosticAgg_RegGen_six_point_family
-- name    : PriorAgnosticAgg.RegGen_six_point_family
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:14:54.373933+00:00
-- url     : https://prove2.me/theorems/4610a35e-fa7d-54b2-b6bf-f08219c166bf
-- title:
--   One-parameter family of six-point regret lower bounds
-- statement:
--   **A one-parameter family of six-point lower bounds.** Let $R_{01}(f)$ be the worst-case expected squared regret of an aggregator $f$ in the two-expert model of Section 3 (binary state determined by the experts' joint information), and $R_{\mathrm{Gen}}(f)$ the worst case over all binary-state information structures (Section 4.2). Both have minimax value $\tfrac14$.
--
--   For $0<d<\tfrac12$ put $L=\tfrac12-d$, $H=\tfrac12+d$ and
--   $$p=\frac{1+2d}{6-4d},\qquad q=\frac{1-2d}{6-4d}.$$
--   Then for every $f:\mathbb R^2\to\mathbb R$, both $R_{01}(f)$ and $R_{\mathrm{Gen}}(f)$ are at least
--   $$p\,f(L,L)^2+q\bigl(f(L,\tfrac12)-1\bigr)^2+q\bigl(f(\tfrac12,L)-1\bigr)^2+q\,f(\tfrac12,H)^2+q\,f(H,\tfrac12)^2+p\bigl(f(H,H)-1\bigr)^2 .$$
--
--   Each bound is the regret of one calibrated joint law of reports and state. It puts mass $p$ on $(L,L,0)$ and $(H,H,1)$, and mass $q$ on each of $(L,\tfrac12,1)$, $(\tfrac12,L,1)$, $(\tfrac12,H,0)$, $(H,\tfrac12,0)$. The case $d=\tfrac14$ is the earlier six-point test. Letting $d$ vary gives a test at every scale around the uninformative forecast $\tfrac12$.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4; Section 3 (two-expert model with binary state)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_six_point_family (f : ℝ → ℝ → ℝ) (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1 / 2) :
    (((1 + 2 * d) / (6 - 4 * d) * f (1 / 2 - d) (1 / 2 - d) ^ 2
        + (1 - 2 * d) / (6 - 4 * d) * (f (1 / 2 - d) (1 / 2) - 1) ^ 2
        + (1 - 2 * d) / (6 - 4 * d) * (f (1 / 2) (1 / 2 - d) - 1) ^ 2
        + (1 - 2 * d) / (6 - 4 * d) * f (1 / 2) (1 / 2 + d) ^ 2
        + (1 - 2 * d) / (6 - 4 * d) * f (1 / 2 + d) (1 / 2) ^ 2
        + (1 + 2 * d) / (6 - 4 * d) * (f (1 / 2 + d) (1 / 2 + d) - 1) ^ 2 : ℝ) : EReal)
      ≤ Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
    (((1 + 2 * d) / (6 - 4 * d) * f (1 / 2 - d) (1 / 2 - d) ^ 2
        + (1 - 2 * d) / (6 - 4 * d) * (f (1 / 2 - d) (1 / 2) - 1) ^ 2
        + (1 - 2 * d) / (6 - 4 * d) * (f (1 / 2) (1 / 2 - d) - 1) ^ 2
        + (1 - 2 * d) / (6 - 4 * d) * f (1 / 2) (1 / 2 + d) ^ 2
        + (1 - 2 * d) / (6 - 4 * d) * f (1 / 2 + d) (1 / 2) ^ 2
        + (1 + 2 * d) / (6 - 4 * d) * (f (1 / 2 + d) (1 / 2 + d) - 1) ^ 2 : ℝ) : EReal)
      ≤ RegGen.{u} f := by sorry
end PriorAgnosticAgg
