-- Prove2me | Theorems.hex_16.hex_7d.Thm_Sublemma_MO_mo_350570
-- name    : Sublemma.MO.mo_350570
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:54:21.205395+00:00
-- url     : https://prove2.me/theorems/167da886-b079-5cdb-8900-24b2bce64ebd
-- title:
--   First-order optimality for a quadratic program
-- statement:
--   Suppose $D$ is a symmetric real matrix and $x_*$ minimizes $c\cdot x+\tfrac12 x\cdot Dx$ subject to $Ax\ge b$ and $x\ge0$. Prove that $x_*$ also minimizes the linear objective $(c+x_*^T D)\cdot x$ over the same feasible set.
-- source:
--   https://mathoverflow.net/questions/350570

import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.Real.Lemmas
import Definitions.hex_5e.hex_a1.Def_Sublemma_Defs_mo_350570

set_option autoImplicit false

open Sublemma.Defs.mo_350570
open Matrix
open Problem

namespace Sublemma.MO
theorem mo_350570 : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
      (D : Matrix (Fin n) (Fin n) ℝ), D.IsSymm →
      ∀ xs : Fin n → ℝ, Feasible A b xs → (∀ x, Feasible A b x → Q c D xs ≤ Q c D x) →
        ∀ x, Feasible A b x → (c + xs ᵥ* D) ⬝ᵥ xs ≤ (c + xs ᵥ* D) ⬝ᵥ x := by sorry
end Sublemma.MO
