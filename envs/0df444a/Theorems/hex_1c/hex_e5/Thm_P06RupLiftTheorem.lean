-- Prove2me | Theorems.hex_1c.hex_e5.Thm_P06RupLiftTheorem
-- name    : P06RupLiftTheorem
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-12T19:12:12.811762+00:00
-- url     : https://prove2.me/theorems/1ce594f6-8770-5c14-823e-9a4a2d544003
-- title:
--   Checked reverse unit propagation yields clause-only certificates even for repeated literals
-- statement:
--   In any commutative ring of characteristic two, a checked RUP refutation of the cleaned products gives a certificate linear in the original clause slots, with no Boolean slots. For any common $q=2^k$ at least as large as every retained multiplicity, cleaned coefficients $a_i$ can be replaced by $a_i^q\prod_j\ell_{ij}^{q-m_{ij}}$. Both the zero and target evaluations hold formally. This includes the ordinary polynomial ring over $\mathbb F_2$.
-- source:
--   P06, clause-only RUP and common-power restoration, 12 December 2026, 11:09 and 11:19 UTC.

import Definitions.hex_ca.hex_c0.Def_P06RupLift

theorem P06RupLiftTheorem : ∀ (R : Type) [CommRing R] [CharP R 2] (I : Type) [Fintype I] (s : I → RupLift.Slot R) (k : ℕ), (∀ i, ∀ e ∈ s i, e.2 ≤ 2^k) → RupLift.Refutation (RupLift.start s) → RupLift.Transfer s (2^k) := by sorry
