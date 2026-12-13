-- Prove2me | solution 2 for Auto.aux_continuous_fintype_tensor
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:28:28.053173+00:00
-- url     : https://prove2.me/submissions/0fba10a8-a0ae-407c-a9d1-8d19cecd0a05

module
public import Mathlib
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Metric Set Filter Topology
open scoped BigOperators ENNReal Function
theorem solution {ι : Type*} [Fintype ι]
    {d : ι → ℕ} {𝕜 : Type*} [NormedField 𝕜]
    {f : ∀ i, EuclideanSpace ℝ (Fin (d i)) → 𝕜} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x : ∀ i, EuclideanSpace ℝ (Fin (d i)) ↦ ∏ i, f i (x i)) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold EuclideanSpace; first | fun_prop | continuity | measurability | simp_all | aesop)
