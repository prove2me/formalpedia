-- Prove2me | solution 1 for FD1D.SupplyConfiguration.expectedActualDistance_le_one_cell
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:41:20.209875+00:00
-- url     : https://prove2.me/submissions/c66acbbc-0d89-4128-b017-c37967eced4b

import Definitions.hex_45.hex_b9.Def_FD1D_Transport
import Definitions.hex_f5.hex_af.Def_FD1D_Markov
import Definitions.hex_82.hex_8c.Def_FD1D_Tree
import Definitions.hex_51.hex_17.Def_FD1D_Spatial
import Theorems.hex_fd.hex_a8.Thm_FD1D_SupplyConfiguration_countState_apply
import Theorems.hex_86.hex_b2.Thm_FD1D_SupplyConfiguration_selectedSupplyPoint_sub_quantile_le_ae
import Theorems.hex_5d.hex_45.Thm_FD1D_SupplyConfiguration_selectedSupplyDistance_integrable
import Theorems.hex_a5.hex_8d.Thm_FD1D_SupplyConfiguration_quantileDistance_integrable
import Theorems.hex_0b.hex_ea.Thm_FD1D_DeletionRule_kernel_apply
import Theorems.hex_cd.hex_98.Thm_FD1D_FiniteLaw_expect_const
import Theorems.hex_ef.hex_35.Thm_FD1D_MonotoneQuantilePolicy_quantileDistance_eq_cdfTransportArea
import Theorems.hex_b5.hex_75.Thm_FD1D_weightedLevel_zero
attribute [local simp] FD1D.DeletionRule.kernel_apply
attribute [local simp] FD1D.FiniteLaw.expect_const
attribute [local simp] FD1D.weightedLevel_zero


attribute [local simp] FD1D.SupplyConfiguration.countState_apply

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators ENNReal NNReal Topology
open Set MeasureTheory
open FD1D.SupplyConfiguration
variable {L m : ℕ}
namespace FD1D.SupplyConfiguration
theorem _root_.solution
    (C : SupplyConfiguration L m) (q : DyadicMass L)
    (hq : q.IsProbability) (hsupport : C.Supports q)
    (fallback : Fin m) :
    C.expectedActualDistance q fallback ≤
      dyadicCellWidth L +
        cdfTransportArea (fun z => q.piecewiseCDF z - z) := by
  have hselected := C.selectedSupplyDistance_integrable q fallback
  have hquant := quantileDistance_integrable q hq
  have hconst :
      IntegrableOn (fun _ : ℝ => dyadicCellWidth L) (Icc (0 : ℝ) 1) :=
    integrableOn_const (C := dyadicCellWidth L) (by simp [Real.volume_Icc])
  have hrhs :
      IntegrableOn
        (fun u => dyadicCellWidth L + |q.quantile u - u|)
        (Icc (0 : ℝ) 1) :=
    hconst.add hquant
  have hclose := C.selectedSupplyPoint_sub_quantile_le_ae
    q hq hsupport fallback
  calc
    C.expectedActualDistance q fallback ≤
        ∫ u in Icc (0 : ℝ) 1,
          dyadicCellWidth L + |q.quantile u - u| := by
      apply integral_mono_ae hselected hrhs
      have hclose' :
          ∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) 1),
            |C.selectedSupplyPoint q fallback u - q.quantile u| ≤
              dyadicCellWidth L := by
        simpa [DyadicMass.uniformDemand] using hclose
      filter_upwards [hclose'] with u hu
      calc
        |C.selectedSupplyPoint q fallback u - u| ≤
            |C.selectedSupplyPoint q fallback u - q.quantile u| +
              |q.quantile u - u| := abs_sub_le _ _ _
        _ ≤ dyadicCellWidth L + |q.quantile u - u| := by
          linarith
    _ = dyadicCellWidth L +
        ∫ u in Icc (0 : ℝ) 1, |q.quantile u - u| := by
      rw [MeasureTheory.integral_add hconst hquant]
      simp
    _ = dyadicCellWidth L +
        cdfTransportArea (fun z => q.piecewiseCDF z - z) := by
      congr 1
      change (q.quantilePolicy hq).quantileDistance =
        cdfTransportArea (fun z => q.piecewiseCDF z - z)
      exact (q.quantilePolicy hq).quantileDistance_eq_cdfTransportArea
end FD1D.SupplyConfiguration
