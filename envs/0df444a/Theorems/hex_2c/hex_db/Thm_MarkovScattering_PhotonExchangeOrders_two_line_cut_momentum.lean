-- Prove2me | Theorems.hex_2c.hex_db.Thm_MarkovScattering_PhotonExchangeOrders_two_line_cut_momentum
-- name    : MarkovScattering.PhotonExchangeOrders.two_line_cut_momentum
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:24:50.707723+00:00
-- url     : https://prove2.me/theorems/2cdb10a9-df16-4891-95d0-e9aa03bdce89
-- title:
--   Cut momentum is conserved with the signed sum of crossing photons
-- statement:
--   Let $A$ and $B$ be the sets of labels in the cut prefixes of two distinguishable matter lines. Photon momentum $q_i$ flows from line A to line B. With incoming momenta $p_A,p_B$, the intermediate matter momenta are $p_A-q_A$ and $p_B+q_B$, where $q_U=\sum_{i\in U}q_i$. Their sum plus the signed crossing momentum $q_{A\setminus B}-q_{B\setminus A}$ equals $p_A+p_B$. For three exchanged photons with $A=\{j,c\}$ and $B=\{j\}$, the crossing momentum is $q_c$.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/814c735e5e3e5c4ca4d0d8c07230971078a4c100/MarkovScattering/PhotonExchangeOrders.lean#L103-L116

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
variable {ι V : Type*} [DecidableEq ι] [AddCommGroup V]

theorem MarkovScattering.PhotonExchangeOrders.two_line_cut_momentum (q : ι → V) (pA pB : V) (A B : Finset ι) :
    (pA - ∑ i ∈ A, q i) + (pB + ∑ i ∈ B, q i) +
      ((∑ i ∈ A \ B, q i) - ∑ i ∈ B \ A, q i) = pA + pB := by sorry
