-- Prove2me | Theorems.hex_31.hex_bc.Thm_Noncomputability_Advances_base_power
-- name    : Noncomputability.Advances.base_power
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:20:16.877983+00:00
-- url     : https://prove2.me/theorems/31bc2725-eae6-50c4-a89b-80805bfc6e7c
-- title:
--   Grouping channel uses raises the overlap base to a power
-- statement:
--   Fix a finite-dimensional channel $N$ and a Stinespring isometry $V$ with range projection $\Pi=VV^*$. For $R\ge0$ and $n\ge1$ let $\omega_n(R)$ be the largest squared norm of $\Pi^{\otimes n}\phi$ over unit vectors $\phi$ of Schmidt rank at most $2^{\lfloor nR\rfloor}$ across all output registers versus all environment registers. Write $\Lambda_N(R)$ for the supremum of the $n$th roots of these overlaps.
--
--   For every integer $m\ge1$,
--
--   $$
--   \Lambda_{N^{\otimes m}}(mR)=\Lambda_N(R)^m.
--   $$
--
--   This identity amplifies any strict decay into a prescribed bound below one.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section VIII, proof of Corollary 7, lines 2127–2132.

import Definitions.hex_aa.hex_8a.Def_NCOverlap
import Definitions.hex_e2.hex_6b.Def_NCModel
open Noncomputability Noncomputability.Advances
open Filter Topology

theorem Noncomputability.Advances.base_power (T : Channel) (R : ℝ) (hR : 0 ≤ R) (m : ℕ) :
    Lambda (T.power m) ((↑(m+1:ℕ):ℝ)*R) = (Lambda T R)^(m+1) := by sorry
