-- Prove2me | Theorems.hex_36.hex_07.Thm_Hadamard_General_tprod_sigma_weierstrass_E_eq_tprod_pow_generic
-- name    : Hadamard.General.tprod_sigma_weierstrass_E_eq_tprod_pow_generic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:44:14.666259+00:00
-- url     : https://prove2.me/theorems/3607209b-d2e8-57af-af6d-5090b8fa6f5a
-- title:
--   General: tprod sigma weierstrass E eq tprod pow generic
-- statement:
--   **Generic sigma tprod reindexing for the Weierstrass product.**
--
--   General type-theoretic version: given an index type `ι`, a family `z : ι → ℂ`
--   of nonzero points, a multiplicity function `m : ι → ℕ`, and summability of
--   the weighted inverse power, the sigma tprod over `Σ i, Fin (m i)` equals the
--   iterated power form `∏' i, E_p(s/z i)^(m i)`.
--
--   **Elaboration note.** Using `hmul.tprod_sigma` directly triggers a `whnf`
--   timeout from typeclass resolution exploring instance candidates. We work
--   around this by passing the inner multipliability explicitly via
--   `Multipliable.tprod_sigma'`, which bypasses the automatic `sigma_factor`
--   derivation.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/General/Factorization.lean#L1195-L1244
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/General/Factorization.lean#L1195-L1244

import Definitions.hex_7f.hex_c5.Def_Hadamard_OrderOne_LogDerivMultiplicity
import Definitions.hex_88.hex_36.Def_Hadamard_OrderOne_SummabilityMultiplicity
import Definitions.hex_91.hex_fa.Def_Hadamard_OrderOne_QuotientCancellation
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_37.hex_34.Def_Hadamard_ZeroSetMultiplicity
import Definitions.hex_29.hex_cf.Def_Hadamard_Theorem
import Definitions.hex_d9.hex_c6.Def_Hadamard_General_Factorization
set_option autoImplicit false
open scoped BigOperators
open Complex Real Filter Topology
open Hadamard
open Hadamard.General

theorem Hadamard.General.tprod_sigma_weierstrass_E_eq_tprod_pow_generic
    {ι : Type 0} [Countable ι] {z : ι → ℂ} {m : ι → ℕ} {p : ℕ}
    (hz0 : ∀ i : ι, z i ≠ 0)
    (hsum : Summable (fun i : ι => (m i : ℝ) / ‖z i‖ ^ (p + 1)))
    (s : ℂ) :
    (∏' j : Σ i : ι, Fin (m i), weierstrass_E p (s / z j.1)) =
      ∏' i : ι, weierstrass_E p (s / z i) ^ m i := by sorry
