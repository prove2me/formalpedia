-- Prove2me | solution 1 for Besicovitch.Example.exists_cellLength_lt_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:59:52.994726+00:00
-- url     : https://prove2.me/submissions/140f7bbc-0f7f-4122-969a-5c4463631e2c

module
public import Definitions.hex_2b.hex_9d.Def_Besicovitch_Example_Plane
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_c8.hex_9e.Def_Besicovitch_Example_LowerDensity
public import Theorems.hex_bd.hex_15.Thm_Besicovitch_Example_cellLength_antitone
public import Theorems.hex_64.hex_0a.Thm_Besicovitch_Example_tendsto_cellLength


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution {r : ℝ} (hr : 0 < r) {n₀ : ℕ}
    (hr₀ : r ≤ cellLength n₀) :
    ∃ n, n₀ ≤ n ∧ cellLength (n + 1) < r ∧ r ≤ cellLength n := by
  classical
  have hex : ∃ m, cellLength m < r := (tendsto_cellLength.eventually (gt_mem_nhds hr)).exists
  have hspec := Nat.find_spec hex
  have hlt : n₀ < Nat.find hex := by
    by_contra h
    have h' := cellLength_antitone (not_lt.mp h)
    exact lt_irrefl _ (hspec.trans_le (hr₀.trans h'))
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := ⟨Nat.find hex - 1, by omega⟩
  refine ⟨n, by omega, ?_, not_lt.mp (Nat.find_min hex (by omega))⟩
  rwa [hn] at hspec
end Besicovitch.Example
