-- Prove2me | solution 1 for CVQKD.Discrete.coldDrop_mono
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:41:27.364409+00:00
-- url     : https://prove2.me/submissions/3f61a0f7-c569-421a-8bd8-dbf114e70ca0

import Definitions.hex_a2.hex_4a.Def_CVQKD_Discrete_Correction_Correction
import Definitions.hex_bc.hex_86.Def_CVQKD_Discrete_Correction_Derivative
import Definitions.hex_b9.hex_16.Def_CVQKD_Discrete_Correction_Interval
import Theorems.hex_e5.hex_76.Thm_CVQKD_Discrete_reciprocal_difference

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

theorem solution {x t u : ℝ} (hx : 0 < x) (ht : 0 ≤ t) (htu : t ≤ u)
    (hu : u < 1) : coldDrop t x ≤ coldDrop u x := by
  have he (v : ℝ) (hv : 0 ≤ v) (hv' : v < 1) :
      thermalReciprocal 1 v - thermalReciprocal (1+x) v = coldDrop v x := by
    have hp := sub_pos.mpr hv'
    have hq := sub_pos.mpr (Real.rpow_lt_one hv hv' (by positivity : 0 < 1+x))
    rw [thermalReciprocal,thermalReciprocal,Real.rpow_one,coldDrop]
    field_simp
    ring
  have h := reciprocal_difference zero_lt_one (show 1 ≤ 1+x by linarith) ht htu hu
  rwa [he t ht (htu.trans_lt hu),he u (ht.trans htu) hu] at h
