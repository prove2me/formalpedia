-- Prove2me | Theorems.hex_2c.hex_15.Thm_MarkovScattering_PhotonExchangeOrders_three_photon_exchange_six_orders
-- name    : MarkovScattering.PhotonExchangeOrders.three_photon_exchange_six_orders
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:25:18.918848+00:00
-- url     : https://prove2.me/theorems/2c15f237-64f6-5a43-b0fa-354dd0eca405
-- title:
--   Six relative orderings for three-photon exchange
-- statement:
--   Let $F(a,b)$ be the evaluated contribution of a labeled three-photon exchange diagram between two distinguishable matter lines, with $a,b$ permutations of the three photons. If common relabeling preserves the evaluation, the sum of all 36 labeled contributions divided by six equals the sum of the six contributions with the identity ordering on the first line and each relative ordering on the second.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/814c735e5e3e5c4ca4d0d8c07230971078a4c100/MarkovScattering/PhotonExchangeOrders.lean#L79-L85

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

set_option autoImplicit false

open scoped BigOperators Nat

variable {K G : Type*}

theorem MarkovScattering.PhotonExchangeOrders.three_photon_exchange_six_orders [Field K] [CharZero K]
    (F : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → K)
    (relabel : ∀ g a b, F (g * a) (g * b) = F a b) :
    (∑ a, ∑ b, F a b) / 6 = ∑ r, F 1 r := by sorry
