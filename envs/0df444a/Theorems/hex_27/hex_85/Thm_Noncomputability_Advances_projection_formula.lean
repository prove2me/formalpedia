-- Prove2me | Theorems.hex_27.hex_85.Thm_Noncomputability_Advances_projection_formula
-- name    : Noncomputability.Advances.projection_formula
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:16:49.114301+00:00
-- url     : https://prove2.me/theorems/2785827e-49e5-5b2e-a24d-5b79c71cdb4b
-- title:
--   The geometric and spectral definitions of the overlap base agree
-- statement:
--   Let $N$ be a finite-dimensional channel with Stinespring isometry $V$ and range projection $\Pi=VV^*$. For a real $R$ and each $n\ge1$ put $K_n=2^{\max(0,\lfloor nR\rfloor)}$. Let $\omega_n$ be the maximal leading $K_n$ eigenvalue mass of the output of $N^{\otimes n}$ over pure block inputs, padding by zeros.
--
--   The infimum of the nonnegative bases $b$ such that $\|\Pi^{\otimes n}y\|^2\le b^n$ at every length for all unit vectors of Schmidt rank at most $K_n$ equals
--
--   $$
--   \Lambda_N(R)=\sup_{n\ge1}\omega_n^{1/n}.
--   $$
--
--   This permits computation problems to be posed directly on projection matrices without supplying an isometry to the algorithm.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section VIII, lines 1939–1964.

import Definitions.hex_66.hex_80.Def_NCInterfaces
open Noncomputability Noncomputability.Advances
open scoped Matrix

theorem Noncomputability.Advances.projection_formula (T : Channel) (R : ℝ) :
    let V : Matrix (Fin T.output × Fin T.env) (Fin T.input) ℂ :=
      Matrix.of fun p i => T.kraus.kraus p.2 p.1 i
    projectionBase (V * Vᴴ) R = Lambda T R := by sorry
