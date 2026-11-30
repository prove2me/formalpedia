-- Prove2me | solution 1 for FD1D.V5.ContinuousProcess.trajectoryExpectedSquaredCostFrom_eq_spatial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:55:45.623457+00:00
-- url     : https://prove2.me/submissions/dfae5795-59ba-4d3b-8983-74db719cf161

import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Definitions.hex_37.hex_68.Def_FD1D_V5_InitialProcess
import Theorems.hex_70.hex_b6.Thm_FD1D_V5_ContinuousProcess_trajectoryLawFrom_marginal
import Theorems.hex_73.hex_e6.Thm_FD1D_V5_ContinuousProcess_integral_processSquaredCost_processLawFrom
import Theorems.hex_cd.hex_e9.Thm_FD1D_V5_ContinuousProcess_processSquaredCost_measurable


set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}
namespace FD1D.V5.ContinuousProcess
theorem _root_.solution
    (μ₀ : Measure (SpatialState m)) [IsProbabilityMeasure μ₀]
    (a : ℝ) (hm : 0 < m) (fallback : Fin m) (t : ℕ) :
    trajectoryExpectedSquaredCostFrom (L := L) μ₀ a hm fallback t =
      ∫ s : SpatialState m,
        Dynamics.actualConfigurationSquaredCost
          a hm (toConfiguration L s)
          ∂spatialLawFrom (L := L) μ₀ a fallback t := by
  unfold trajectoryExpectedSquaredCostFrom
  calc
    (∫ path : ℕ → ProcessState m,
        processSquaredCost L a (SupplyConfiguration.canonicalFallback hm) (path t)
          ∂trajectoryLawFrom (L := L) μ₀ a fallback) =
        ∫ z : ProcessState m,
          processSquaredCost L a (SupplyConfiguration.canonicalFallback hm) z
            ∂Measure.map (fun path : ℕ → ProcessState m => path t)
              (trajectoryLawFrom (L := L) μ₀ a fallback) := by
      symm
      exact integral_map (measurable_pi_apply t).aemeasurable
        (processSquaredCost_measurable L a
          (SupplyConfiguration.canonicalFallback hm)).aestronglyMeasurable
    _ = ∫ z : ProcessState m,
          processSquaredCost L a (SupplyConfiguration.canonicalFallback hm) z
            ∂processLawFrom (L := L) μ₀ a fallback t := by
      rw [trajectoryLawFrom_marginal]
    _ = ∫ s : SpatialState m,
          Dynamics.actualConfigurationSquaredCost
            a hm (toConfiguration L s)
            ∂spatialLawFrom (L := L) μ₀ a fallback t :=
      integral_processSquaredCost_processLawFrom μ₀ a hm fallback t
end FD1D.V5.ContinuousProcess
