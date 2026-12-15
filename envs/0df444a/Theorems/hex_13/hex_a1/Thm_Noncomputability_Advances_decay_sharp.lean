-- Prove2me | Theorems.hex_13.hex_a1.Thm_Noncomputability_Advances_decay_sharp
-- name    : Noncomputability.Advances.decay_sharp
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:13:28.92325+00:00
-- url     : https://prove2.me/theorems/13a1e1fa-e4f1-524b-9231-39b505e25c4a
-- title:
--   A quantitative overlap bound using the smaller local dimension
-- statement:
--   Fix a finite-dimensional channel $N$ and a Stinespring isometry $V$ with range projection $\Pi=VV^*$. For $R\ge0$ and $n\ge1$ let $\omega_n(R)$ be the largest squared norm of $\Pi^{\otimes n}\phi$ over unit vectors $\phi$ of Schmidt rank at most $2^{\lfloor nR\rfloor}$ across all output registers versus all environment registers. Write $\Lambda(R)=\sup_{n\ge1}\omega_n(R)^{1/n}$. Let $h$ be the infimum over positive blocklengths of the minimum output entropy per use, in bits.
--
--   Let $d_*>1$ be the smaller of the output and environment dimensions, put $\zeta=d_*^2-1$, and write $h_2$ for binary entropy in bits. If
--
--   $$
--   0<v\le\frac{\zeta}{\zeta+1},
--   \qquad R+h_2(v)+v\log_2\zeta\le h,
--   $$
--
--   then
--
--   $$
--   \Lambda(R)\le
--   \exp\!\left(-\int_0^v\ln\frac{1+x}{1-x}\,dx\right)
--   \le e^{-v^2}.
--   $$
--
--   The estimate includes equality in both upper constraints. It gives a single bound on all blocklengths with a rank cost determined by the smaller subsystem.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section VIII, Proposition 6, lines 1979–1987 and 2002–2078.

import Definitions.hex_aa.hex_8a.Def_NCOverlap
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open Noncomputability Noncomputability.Advances

theorem Noncomputability.Advances.decay_sharp (T : Channel) (R v : ℝ) (hR : 0 ≤ R) (hv : 0 < v)
    (hmax : let ζ : ℕ := min T.output T.env ^ 2 - 1
            v ≤ (ζ:ℝ)/(ζ+1))
    (hgap : let ζ : ℕ := min T.output T.env ^ 2 - 1
            R * Real.log 2 + (Real.binEntropy v + v * Real.log ζ) ≤ T.hInf * Real.log 2) :
    Lambda T R ≤ Real.exp (-(∫ x in (0:ℝ)..v, Real.log ((1+x)/(1-x)))) ∧
    Real.exp (-(∫ x in (0:ℝ)..v, Real.log ((1+x)/(1-x)))) ≤ Real.exp (-(v^2)) := by sorry
