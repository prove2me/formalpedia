-- Prove2me | Theorems.hex_2a.hex_61.Thm_Noncomputability_Advances_decay_lower
-- name    : Noncomputability.Advances.decay_lower
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:14:32.387395+00:00
-- url     : https://prove2.me/theorems/2a616d56-f582-510b-87b9-752ac95a8520
-- title:
--   A lower bound on the exponential base from minimum output entropy
-- statement:
--   Fix a finite-dimensional channel $N$ and a Stinespring isometry $V$ with range projection $\Pi=VV^*$. For $R\ge0$ and $n\ge1$ let $\omega_n(R)$ be the largest squared norm of $\Pi^{\otimes n}\phi$ over unit vectors $\phi$ of Schmidt rank at most $2^{\lfloor nR\rfloor}$ across all output registers versus all environment registers. Write $\Lambda(R)=\sup_{n\ge1}\omega_n(R)^{1/n}$. Let $h$ be the infimum over positive blocklengths of the minimum output entropy per use, in bits.
--
--   The base satisfies
--
--   $$
--   \Lambda(R)\ge\min\{1,2^{R-h}\}.
--   $$
--
--   In particular, the overlap exponent in bits is at most $h-R$ below threshold, and the base is one at and above threshold.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section VIII, Proposition 6, lines 1971–2000.

import Definitions.hex_aa.hex_8a.Def_NCOverlap
open Noncomputability Noncomputability.Advances
open Nonadditivity

theorem Noncomputability.Advances.decay_lower (T : Channel) (R : ℝ) (hR : 0 ≤ R) :
    min 1 ((2 : ℝ) ^ (R - T.hInf)) ≤ Lambda T R := by sorry
