-- Prove2me | Theorems.hex_0c.hex_e0.Thm_MarkovScattering_PhotonExchangeOrders_one_crossing_photon_cut_momentum
-- name    : MarkovScattering.PhotonExchangeOrders.one_crossing_photon_cut_momentum
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T05:44:36.422397+00:00
-- url     : https://prove2.me/theorems/0ce05470-ebab-5bbd-8521-b90329784724
-- title:
--   Momentum conservation for a single photon crossing a two-line cut
-- statement:
--   Suppose two matter lines share a set of photon labels at a cut and the first line has emitted one additional photon. Adding that photon’s momentum to the two intermediate line momenta recovers the total incoming momentum. The statement holds for any finite common prefix and additive commutative momentum group.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/814c735e5e3e5c4ca4d0d8c07230971078a4c100/MarkovScattering/PhotonExchangeOrders.lean#L120-L124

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

theorem MarkovScattering.PhotonExchangeOrders.one_crossing_photon_cut_momentum (q : ι → V) (pA pB : V) (S : Finset ι)
    (c : ι) (hc : c ∉ S) :
    (pA - ∑ i ∈ insert c S, q i) + (pB + ∑ i ∈ S, q i) + q c = pA + pB := by sorry
