-- Prove2me | Theorems.hex_17.hex_16.Thm_QEC_Locality_WeightedBoundaryEdgeRecursion_existsUnique_edgeOwner
-- name    : QEC.Locality.WeightedBoundaryEdgeRecursion.existsUnique_edgeOwner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T17:41:52.986521+00:00
-- url     : https://prove2.me/theorems/1716ca2b-21ea-4353-84b9-983a7613aa6f
-- title:
--   Weighted Boundary Edge Recursion: exists Unique edge Owner
-- statement:
--   The Weighted Boundary Edge Recursion construction uses the exists Unique edge Owner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Locality/SeparatorProfile/WeightedRefinement.lean#L569-L656
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Locality/SeparatorProfile/WeightedRefinement.lean#L569-L656

import Definitions.hex_c9.hex_d0.Def_QEC_Locality_SeparatorProfile_StoppedRecursion
import Definitions.hex_8f.hex_d3.Def_QEC_Locality_SeparatorProfile_Weighted
import Definitions.hex_9e.hex_b8.Def_QEC_Locality_SeparatorProfile_WeightedRefinement
import Theorems.hex_09.hex_ce.Thm_QEC_Locality_EdgeRestrictedStoppedRecursion_existsUnique_edgeOwner

set_option autoImplicit false
open QEC QEC.Locality
universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem QEC.Locality.WeightedBoundaryEdgeRecursion.existsUnique_edgeOwner
    {G : ConnectivityGraph ι} {r spineBudget : Nat}
    {edges : Finset (ι × ι)} {vertices boundary : Finset ι}
    (tree : WeightedBoundaryEdgeRecursion G r spineBudget edges vertices boundary)
    (edge : ι × ι) (hedge : edge ∈ edges) :
    ∃! owner : tree.edgeOwnerType, edge ∈ tree.edgeRegion owner := by sorry
