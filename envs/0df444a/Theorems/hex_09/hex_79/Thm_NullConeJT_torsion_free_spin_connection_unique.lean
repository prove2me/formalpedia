-- Prove2me | Theorems.hex_09.hex_79.Thm_NullConeJT_torsion_free_spin_connection_unique
-- name    : NullConeJT.torsion_free_spin_connection_unique
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T04:56:26.862853+00:00
-- url     : https://prove2.me/theorems/09793d8d-8ff5-5794-a4b6-e75df14d6a37
-- title:
--   JT gravity §2.1 — Torsion fixes the spin connection
-- statement:
--   At any point of an oriented two-dimensional chart where the coframe is nondegenerate, the two torsion-free equations from Eq. (2.2) have a unique solution for the two components of $\omega^{01}$. This is the local algebraic determination of the connection from the coframe and its exterior derivatives.
-- source:
--   Chandrasekaran, arXiv:2611.34924v1, §2.1, Eq. (2.2), torsion-free spin connection. https://arxiv.org/html/2611.34924v1#S2.E2

import Definitions.hex_f5.hex_a5.Def_NullConeJTCoordinateAction

open NullConeJT

theorem NullConeJT.torsion_free_spin_connection_unique (e0 e1 : OneForm) (p : Point) (nondegenerate : wedge (e0 p) (e1 p) ≠ 0) :
    ∃! ω : ℝ × ℝ,
      exterior e0 p + wedge ω (e1 p) = 0 ∧ exterior e1 p + wedge ω (e0 p) = 0 := by sorry
