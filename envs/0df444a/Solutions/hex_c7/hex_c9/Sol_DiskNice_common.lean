-- Prove2me | solution 1 for DiskNice.common
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:43:35.739384+00:00
-- url     : https://prove2.me/submissions/f2d34b66-b19e-4249-abad-8c9fc72b384b

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
public import Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
open DiskNice
variable {w v : ℂ → ℝ}
namespace DiskNice
theorem _root_.solution (hw : DiskNice w) (hv : DiskNice v) :
    ∃ O : Set ℂ, IsOpen O ∧ closedBall (0 : ℂ) 1 ⊆ O ∧ ContDiffOn ℝ 2 w O ∧ ContDiffOn ℝ 2 v O := by
  obtain ⟨O, hO, hDO, hwO, -⟩ := hw
  obtain ⟨O', hO', hDO', hvO, -⟩ := hv
  exact ⟨O ∩ O', hO.inter hO', subset_inter hDO hDO', hwO.mono inter_subset_left,
    hvO.mono inter_subset_right⟩
end DiskNice
