-- Prove2me | Theorems.hex_3b.hex_a9.Thm_MarkovScattering_PhotonExchangeOrders_exchange_integrand_eq_relabel_sum
-- name    : MarkovScattering.PhotonExchangeOrders.exchange_integrand_eq_relabel_sum
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:24:50.820217+00:00
-- url     : https://prove2.me/theorems/3ba90c41-a3c9-43f9-b7e2-0e8f58601e33
-- title:
--   Regroup the two-line photon exchange integrand by relative order
-- statement:
--   Let $n$ photons connect two distinguishable matter lines. For each permutation $a$ of the labels, let $A_a$ be its ordered line-A contribution, and define $B_b$ on line B. Let $C$ be any bilinear contraction of the two line contributions and let $d_i$ be the photon denominators. The symmetrized integrand is $\bigl(n!\prod_i d_i\bigr)^{-1} C(\sum_a A_a,\sum_b B_b)$. It equals the same prefactor times $\sum_r\sum_a C(A_a,B_{ar})$, where $r=a^{-1}b$ is the relative order. For $n=3$, this reorganizes the 36 labeled ordering pairs into six relative orders with six common relabelings each.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/814c735e5e3e5c4ca4d0d8c07230971078a4c100/MarkovScattering/PhotonExchangeOrders.lean#L44-L60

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

theorem MarkovScattering.PhotonExchangeOrders.exchange_integrand_eq_relabel_sum [Field K] {n : ℕ}
    {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module K U] [Module K V] [Module K W]
    (contract : U →ₗ[K] V →ₗ[K] W)
    (lineA : Equiv.Perm (Fin n) → U) (lineB : Equiv.Perm (Fin n) → V)
    (photon : Fin n → K) :
    ((n ! : K)⁻¹ * ∏ i, (photon i)⁻¹) • contract (∑ a, lineA a) (∑ b, lineB b) =
      ((n ! : K)⁻¹ * ∏ i, (photon i)⁻¹) •
        ∑ r, ∑ a, contract (lineA a) (lineB (a * r)) := by sorry
