-- Prove2me | Theorems.hex_10.hex_ba.Thm_MarkovScattering_orderSum_delete
-- name    : MarkovScattering.orderSum_delete
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:14:59.957981+00:00
-- url     : https://prove2.me/theorems/10ba2258-db5f-56f3-be72-e5f509e1c49c
-- title:
--   Delete the first label to factor a weighted order sum
-- statement:
--   Let $S$ be a nonempty finite set in a type with decidable equality and $D$ a field-valued function on finite sets. If $F_D(S)$ sums the products of the reciprocals of all successive nonempty suffix denominators over orders of $S$, then $F_D(S)=\bigl(\sum_{a\in S}F_D(S\setminus\{a\})\bigr)/D(S)$.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/45bd0fd033cb157d155bc20c6c71dd09b4ed55f6/MarkovScattering/Orderings.lean#L94-L107

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Permutation
import Definitions.hex_d6.hex_11.Def_MarkovScatteringPlanar_Orderings

set_option autoImplicit false

open MarkovScattering
open scoped BigOperators
open MarkovScattering
variable {V K : Type*} [DecidableEq V]
noncomputable section
variable [Field K]

theorem MarkovScattering.orderSum_delete (D : Finset V → K) (S : Finset V) (hS : S.Nonempty) :
    orderSum D S = (∑ a ∈ S, orderSum D (S.erase a)) / D S := by sorry
