-- Prove2me | Theorems.hex_19.hex_22.Thm_MarkovScattering_PhotonExchangeOrders_normalized_exchange_sum_eq_relative_orders
-- name    : MarkovScattering.PhotonExchangeOrders.normalized_exchange_sum_eq_relative_orders
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:24:50.31399+00:00
-- url     : https://prove2.me/theorems/1922298b-34c4-52f4-9da2-b0d00efa478c
-- title:
--   Factorial normalization reduces photon exchange to relative orders
-- statement:
--   Let $F(a,b)$ be the evaluated contribution of an ordered pair of distinguishable matter-line diagrams with $n$ exchanged photons. Assume simultaneously relabeling the photons leaves the evaluation unchanged, so $F(ga,gb)=F(a,b)$ for all permutations $g,a,b$. Then $(n!)^{-1}\sum_{a,b}F(a,b)=\sum_r F(1,r)$. At $n=3$, the normalization is $1/6$ and the right-hand side has six terms. An integral can serve as the evaluation when its measure, domain, and regularization justify the relabeling.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/814c735e5e3e5c4ca4d0d8c07230971078a4c100/MarkovScattering/PhotonExchangeOrders.lean#L62-L77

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

theorem MarkovScattering.PhotonExchangeOrders.normalized_exchange_sum_eq_relative_orders [Field K] [CharZero K]
    {n : ℕ} (F : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → K)
    (relabel : ∀ g a b, F (g * a) (g * b) = F a b) :
    (∑ a, ∑ b, F a b) / (n ! : K) = ∑ r, F 1 r := by sorry
