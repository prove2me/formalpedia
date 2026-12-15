-- Prove2me | solution 1 for YangMills.WilsonTransfer.block_diagonal_bound
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T10:29:05.450036+00:00
-- url     : https://prove2.me/submissions/dcb5d61f-32fb-45de-8c8f-dafa909f7c13

import Definitions.hex_01.hex_8b.Def_NormalizedBlockGate_Defs
import Theorems.hex_ef.hex_22.Thm_YangMills_RGRedTeam_diagonal_le_of_amplitude_and_rate
import Theorems.hex_6c.hex_a1.Thm_YangMills_WilsonTransfer_block_rate_bound
open scoped BigOperators ComplexConjugate ComplexOrder
open Filter Topology Set MeasureTheory
open YangMills.WilsonTransfer

theorem solution (c : ℝ) (n : ℕ) :
    YangMills.RGRedTeam.diagonal c blockRatio n ≤
      c ^ 2 * Real.exp (-blockDelta * (blockStep * (n : ℝ))) := by
  apply YangMills.RGRedTeam.diagonal_le_of_amplitude_and_rate
    (sq_nonneg c) (le_refl (c ^ 2)) (by positivity) (by positivity) (_)
  exact block_rate_bound
