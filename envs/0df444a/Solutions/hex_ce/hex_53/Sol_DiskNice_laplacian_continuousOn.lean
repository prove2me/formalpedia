-- Prove2me | solution 1 for DiskNice.laplacian_continuousOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:36:03.623911+00:00
-- url     : https://prove2.me/submissions/cd8f2d85-e789-410a-88e9-10b9a844c49e

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
public import Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono
public import Theorems.hex_ba.hex_f2.Thm_continuousOn_laplacian_of_contDiffOn

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
open DiskNice
variable {w v : ℂ → ℝ}
namespace DiskNice
theorem _root_.solution (hw : DiskNice w) :
    ContinuousOn (Laplacian.laplacian w) (closedBall 0 1) := by
  obtain ⟨O, hO, hDO, hwO, -⟩ := hw
  exact (continuousOn_laplacian_of_contDiffOn hO hwO).mono hDO
end DiskNice
