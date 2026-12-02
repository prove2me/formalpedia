-- Prove2me | solution 1 for UnitaryProducts.PaperProof.walk_leading_limit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:20:46.563159+00:00
-- url     : https://prove2.me/submissions/00108d99-b5e7-43e8-8c78-0b8c1d562da3

module
public import Definitions.hex_61.hex_23.Def_UnitaryProducts_PaperProof_ScalarGapLimits
public import Definitions.hex_82.hex_fc.Def_UnitaryProducts_PaperProof_UniformConstants
public import Definitions.hex_6a.hex_01.Def_UnitaryProducts_PaperProof_WalkCoefficients
public import Theorems.hex_21.hex_4d.Thm_UnitaryProducts_PaperProof_scalar_edge_limits
public import Theorems.hex_2b.hex_71.Thm_UnitaryProducts_PaperProof_tendsto_gap_div_cos
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter
open scoped Topology
open UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution :
    Tendsto (fun θ ↦ walk_leading (2 * π - θ) * θ ^ 3)
      (𝓝[>] 0) (𝓝 (8 / π + 5 * π / 2 + 2)) := by
  obtain ⟨hS, hN, hD, _, _⟩ := scalar_edge_limits
  have hR := tendsto_gap_div_cos
  have h1 := hN.mul (hR.pow 2)
  have h2 := (hN.div_const 4).mul (hS.pow 2)
  have h3 := (hD.const_mul 2).mul hS
  have h4 := hN.mul (hS.pow 2)
  have h := ((h1.add h2).add h3).add h4
  rw [show 1 / (2 * π) * 4 ^ 2 + (1 / (2 * π) / 4) * (2 * π) ^ 2 +
      2 * (1 / (2 * π)) * (2 * π) + 1 / (2 * π) * (2 * π) ^ 2 =
      8 / π + 5 * π / 2 + 2 by field_simp; ring] at h
  convert h using 1
  exact funext fun θ ↦ by dsimp [walk_leading]; ring
end UnitaryProducts.PaperProof
