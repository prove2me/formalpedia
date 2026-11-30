-- Prove2me | Theorems.hex_03.hex_9d.Thm_ParallelPostulate_HyperbolicPlane_hyperbolic_two_parallels
-- name    : ParallelPostulate.HyperbolicPlane.hyperbolic_two_parallels
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-21T18:05:14.531624+00:00
-- url     : https://prove2.me/theorems/039dcf94-0f43-47c3-96fa-6219182a198a
-- title:
--   Hyperbolic Plane: hyperbolic two parallels
-- statement:
--   **Under a negative bound, through a point that is not on a line there are two different
--   lines that do not meet the line.**
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/ParallelPostulate/Geometry.lean#L1189-L1194
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/ParallelPostulate/Geometry.lean#L1189-L1194

module
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Definitions.hex_dd.hex_95.Def_LeanPool_ParallelPostulate_Geometry
set_option autoImplicit true
@[expose] public section
public section
open ParallelPostulate
open ParallelPostulate.HyperbolicPlane
open Pairs
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem ParallelPostulate.HyperbolicPlane.hyperbolic_two_parallels {κ : K} (hκ : κ < 0) {S : Set (K × K)}
    (hS : IsLine (plane κ) S) {P : K × K} (hP : P ∈ plane κ) (hPS : P ∉ S) :
    ∃ M₁ M₂ : Set (K × K), M₁ ≠ M₂ ∧ (IsLine (plane κ) M₁ ∧ P ∈ M₁ ∧ M₁ ∩ S = ∅) ∧
      (IsLine (plane κ) M₂ ∧ P ∈ M₂ ∧ M₂ ∩ S = ∅) := by sorry
