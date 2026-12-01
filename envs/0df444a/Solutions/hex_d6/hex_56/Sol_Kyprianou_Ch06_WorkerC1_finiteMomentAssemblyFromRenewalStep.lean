-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.finiteMomentAssemblyFromRenewalStep
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T00:14:45.68226+00:00
-- url     : https://prove2.me/submissions/5b504c8a-e651-4c42-898f-861505173623

import Mathlib
import Theorems.hex_59.hex_31.Thm_Kyprianou_Ch06_WorkerC1_finiteSquareBoundTwoMulAdd
import Theorems.hex_e8.hex_78.Thm_Kyprianou_Ch06_WorkerC1_geometricTsumTwoMulAdd
import Theorems.hex_c9.hex_5e.Thm_Kyprianou_Ch06_WorkerC1_secondMomentFromRenewalBound
import Theorems.hex_39.hex_fb.Thm_Kyprianou_Ch06_WorkerC1_renewalExpectationPow
set_option autoImplicit false
open MeasureTheory

-- Assembly: renewal step + power + second-moment bound.
-- From E[D 0] = 1 and E[D_{i+1}] = E[D_i] * a, get E[D_i] = a^i via
-- renewalExpectationPow, then apply secondMomentFromRenewalBound.
theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] (D : Nat → Omega → Real) (a c : Real)
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hc : c = 1 - a)
    (hD0 : ∀ i w, 0 ≤ D i w) (hD1 : ∀ i w, D i w ≤ 1)
    (hInt : ∀ i, Integrable (D i) P)
    (hE0 : (∫ w, D 0 w ∂P) = 1)
    (hstep : ∀ i, (∫ w, D (i + 1) w ∂P) = (∫ w, D i w ∂P) * a) (N : Nat) :
    (∫ w, ((c * ∑ i ∈ Finset.range N, D i w)^2) ∂P) ≤ 1 + a := by
  have hExp : ∀ i, (∫ w, D i w ∂P) = a ^ i := by
    have h := Kyprianou.Ch06.WorkerC1.renewalExpectationPow
      (fun i => ∫ w, D i w ∂P) a hE0 hstep
    simpa using h
  exact Kyprianou.Ch06.WorkerC1.secondMomentFromRenewalBound
    P D a c ha0 ha1 hc hD0 hD1 hInt hExp N
