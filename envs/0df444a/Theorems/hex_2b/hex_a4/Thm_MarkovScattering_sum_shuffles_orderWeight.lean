-- Prove2me | Theorems.hex_2b.hex_a4.Thm_MarkovScattering_sum_shuffles_orderWeight
-- name    : MarkovScattering.sum_shuffles_orderWeight
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:16:52.916607+00:00
-- url     : https://prove2.me/theorems/2ba4c9e1-4e59-57eb-98db-591b070ce0e6
-- title:
--   Weighted interleavings factor for additive denominators
-- statement:
--   Let $u,v$ be lists with disjoint supports in a type with decidable equality. Let $D$ assign field-valued denominators to finite sets, with $D(\varnothing)=0$. Suppose $D(A\cup B)=D(A)+D(B)$ for subsets $A,B$ of the respective supports, and that $D(A\cup B)\ne0$ whenever $A\cup B$ is nonempty. The sum over interleavings of the product of reciprocal denominators of each nonempty suffix equals the product of the two separate list weights.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/45bd0fd033cb157d155bc20c6c71dd09b4ed55f6/MarkovScattering/ShuffleOrders.lean#L84-L130

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
import Definitions.hex_f6.hex_09.Def_MarkovScatteringPlanar_Interleavings
import Definitions.hex_d6.hex_11.Def_MarkovScatteringPlanar_Orderings
import Definitions.hex_27.hex_e1.Def_MarkovScatteringPlanar_Shuffle

set_option autoImplicit false

open MarkovScattering
open scoped BigOperators
open MarkovScattering
noncomputable section
variable {V K : Type*} [DecidableEq V] [Field K]

theorem MarkovScattering.sum_shuffles_orderWeight (D : Finset V → K) (u v : List V) (hz : D ∅ = 0)
    (hd : Disjoint u.toFinset v.toFinset)
    (hadd : ∀ A ⊆ u.toFinset, ∀ B ⊆ v.toFinset, D (A ∪ B) = D A + D B)
    (hnz : ∀ A ⊆ u.toFinset, ∀ B ⊆ v.toFinset, (A ∪ B).Nonempty → D (A ∪ B) ≠ 0) :
    (∑ l ∈ shuffles u v, orderWeight D l) = orderWeight D u * orderWeight D v := by sorry
