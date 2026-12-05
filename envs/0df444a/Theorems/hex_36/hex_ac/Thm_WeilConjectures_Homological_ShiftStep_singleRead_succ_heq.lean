-- Prove2me | Theorems.hex_36.hex_ac.Thm_WeilConjectures_Homological_ShiftStep_singleRead_succ_heq
-- name    : WeilConjectures.Homological.ShiftStep.singleRead_succ_heq
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:10:03.986185+00:00
-- url     : https://prove2.me/theorems/36ac5f8d-5d7d-5d08-a2bd-f525ed53f28d
-- title:
--   Recursive description of the shifted reading
-- statement:
--   For an invertible shift step $\sigma$ and $i,q\in\mathbb N$, the reading in degrees $(i+1,q)$ is the inverse of the one-step identification `singleStep` in degrees $(i,i+q)$ followed by the reading in degrees $(i,q)$ (equality up to the degree identification).
--   A *shift step* for a functor $F$ between derived categories (`ShiftStep F`) is a natural isomorphism $F(K[1])\cong F(K)[1]$; for right derived functors it is `rfShift`, and for a functor commuting with shifts it is `ShiftStep.ofCommShift`. A natural transformation $\tau:F\to G$ is *compatible* with steps $\sigma$, $\sigma'$ (`ShiftStep.Compat`) when $\sigma'\circ\tau_{K[1]}=\tau_K[1]\circ\sigma$ for all $K$ (`CompatAt` at one object). `singleRead σ n m` is the resulting identification $H^{n+m}F(A[-n])\cong H^mF(A[0])$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors, their composition and morphisms). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8b.hex_ec.Def_WeilConjectures_Homological_ShiftStep_SingleStep

open WeilConjectures
open WeilConjectures.Homological
open ShiftStep
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] {Φ Ψ : DerivedCategory.Plus A ⥤ DerivedCategory.Plus B}

theorem WeilConjectures.Homological.ShiftStep.singleRead_succ_heq (σ : ShiftStep Φ) [IsIso σ] (i q : ℕ) :
    HEq (σ.singleRead (i + 1) q)
      ((σ.singleStep (i : ℤ) ((i : ℤ) + (q : ℤ))).symm ≪≫ σ.singleRead i q) := by sorry
