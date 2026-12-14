-- Prove2me | Theorems.hex_14.hex_c5.Thm_SolvableHyperfinite_solvableOrbit_hyperfinite
-- name    : SolvableHyperfinite.solvableOrbit_hyperfinite
-- status  : Proved
-- author  : @username
-- created : 2026-12-14T00:45:58.565034+00:00
-- url     : https://prove2.me/theorems/14c52aea-c2bb-556c-b99e-fb92eb18b961
-- title:
--   Theorem 1.1 — Hyperfiniteness of Borel actions of countable solvable groups
-- statement:
--   Let $G$ be a countable solvable group acting Borelly on a standard Borel space $X$. Then its orbit equivalence relation $E_G^X=\{(x,g\cdot x)\mid x\in X,\ g\in G\}$ is hyperfinite. Equivalently, there is an increasing sequence of Borel equivalence relations with finite classes on $X$ whose union equals $E_G^X$ at every pair of points.
-- source:
--   Hyperfiniteness of Borel actions of countable solvable groups, research draft, December 2026, Theorem 1.1, p. 1. TeX SHA-256 52ac533f6574f0962fa926dcdc40d2656a6131843a7dff7c935c5fa3bb49e4b7.

import Definitions.hex_d4.hex_f8.Def_HellmanLevy_CBER_IsHyperfinite
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Group.Arithmetic

set_option autoImplicit false

namespace SolvableHyperfinite

theorem solvableOrbit_hyperfinite (G X : Type*) [Group G] [Countable G] [Group.IsSolvable G]
    [MulAction G X] [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableConstSMul G X] :
    HellmanLevy.CBER.IsHyperfinite (MulAction.orbitRel G X).r := by sorry

end SolvableHyperfinite
