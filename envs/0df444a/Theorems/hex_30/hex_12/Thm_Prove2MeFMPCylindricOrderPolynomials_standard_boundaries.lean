-- Prove2me | Theorems.hex_30.hex_12.Thm_Prove2MeFMPCylindricOrderPolynomials_standard_boundaries
-- name    : Prove2MeFMPCylindricOrderPolynomials.standard_boundaries
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:38:09.293216+00:00
-- url     : https://prove2.me/theorems/30125634-554e-5331-9555-206e38dbebe9
-- title:
--   Nonnegative order-polynomial coefficients for standard periodic boundaries
-- statement:
--   For every nonempty row period with weakly decreasing inner and outer partitions, standard periodic seams and an acyclic cell graph, there is a rational order polynomial with all coefficients nonnegative. [Original source](https://arxiv.org/abs/2503.16403) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/fmp-cylindric/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/fmp-cylindric/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/fmp-cylindric/FORMALIZATION.md)
-- source:
--   Ferroni–Morales–Panova, Conjecture 7.9 and §7.2, displayed seam inequalities (7.1), https://arxiv.org/abs/2503.16403

import Definitions.hex_ca.hex_26.Def_Prove2MeFMPCylindricOrderPolynomials

open Prove2MeFMPCylindricOrderPolynomials

open scoped BigOperators

theorem Prove2MeFMPCylindricOrderPolynomials.standard_boundaries (S : Shape) (hS : Standard S) (hA : Acyclic S) :
    ∃ p : Polynomial ℚ, Counts S p ∧ ∀ j : ℕ, 0 ≤ p.coeff j := by sorry
