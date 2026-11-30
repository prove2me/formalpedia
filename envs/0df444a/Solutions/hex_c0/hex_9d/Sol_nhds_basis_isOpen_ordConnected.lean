-- Prove2me | solution 1 for nhds_basis_isOpen_ordConnected
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:18:18.355146+00:00
-- url     : https://prove2.me/submissions/b04ac1dd-9544-4037-a3eb-c61d5c0d0155

import Theorems.hex_90.hex_8d.Thm_isTopologicalBasis_isOpen_ordConnected
import Mathlib.Topology.Order.T5

/-
Copyright (c) 2026 Yongxi Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yongxi Lin
-/

/-!
# Hereditary separability of linear orders

In this file we prove some results about a separable linearly ordered topological space.

## Main results

* `exists_isOpen_ordConnected_mem_subset`: every point of an open set has an open order connected
  neighbourhood contained in that set.
* `isTopologicalBasis_isOpen_ordConnected`: the open order connected sets form a topological basis.
* `countable_ofPred_isolated_subtype`: in a separable linearly ordered topological space, the
  points of a subset that are isolated in the subspace topology form a countable set.
* `countable_ofPred_isolated_within`: the same statement for the points `x ∈ s` with
  `𝓝[s \ {x}] x = ⊥`, as a set in `α`.
* `Set.separableSpace`: a separable linearly ordered topological space is hereditarily separable.

## TODO

Define the class of GO-spaces and generalize the hereditary separability result.

-/

public section

open Filter Set TopologicalSpace
open scoped Topology

variable {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]


theorem solution (x : α) :
    (𝓝 x).HasBasis (fun V : Set α ↦ (IsOpen V ∧ V.OrdConnected) ∧ x ∈ V) id :=
  isTopologicalBasis_isOpen_ordConnected.nhds_hasBasis
