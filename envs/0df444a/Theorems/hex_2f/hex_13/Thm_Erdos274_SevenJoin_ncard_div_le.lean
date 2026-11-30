-- Prove2me | Theorems.hex_2f.hex_13.Thm_Erdos274_SevenJoin_ncard_div_le
-- name    : Erdos274.SevenJoin.ncard_div_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:59:55.780788+00:00
-- url     : https://prove2.me/theorems/2f135cdb-9ce2-49e2-a9f4-5b7f7505db0f
-- title:
--   Seven Join: ncard div le
-- statement:
--   **The fibre count as an index sum**: `|Ω|/[G:F] ≤ ∑_{j∈T} 1/[G:Hⱼ]`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/CoveringWeights.lean#L49-L73
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/CoveringWeights.lean#L49-L73

module
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Definitions.hex_b6.hex_17.Def_Erdos274_KnownCases_Solvable_QuotientShadow_Basic
public import Mathlib.Algebra.BigOperators.Field
public import Definitions.hex_f5.hex_8a.Def_Erdos274_KnownCases_Solvable_CoveringWeights
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.SevenJoin
open Set QuotientShadow ExpWeight ApexCharging DivisorWeight
open scoped ENNReal NNReal Pointwise
universe u v
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G)
omit [Fintype G]

theorem Erdos274.SevenJoin.ncard_div_le [Finite G] (Ω : Set (G ⧸ F)) (T : Finset κ)
    (hΩ : Nat.card F * Ω.ncard ≤ ∑ j ∈ T, Nat.card (C.parts j)) :
    ((Ω.ncard : ℝ≥0) / F.index : ℝ≥0) ≤ ∑ j ∈ T, ((C.parts j).index : ℝ≥0)⁻¹ := by sorry
