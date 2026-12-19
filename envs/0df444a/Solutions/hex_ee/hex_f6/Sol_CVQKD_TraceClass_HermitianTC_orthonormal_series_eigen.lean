-- Prove2me | solution 1 for CVQKD.TraceClass.HermitianTC.orthonormal_series_eigen
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:28.335196+00:00
-- url     : https://prove2.me/submissions/ad018ba7-4713-43a0-a1f1-0338cbc37fd9

import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

noncomputable section

/-! The elementary eigenvector and support consequences of a positive
orthonormal rank-one series in the genuine trace norm. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
open CVQKD
open CVQKD.TraceClass
open CVQKD.TraceClass.HermitianTC
open InnerProductSpace
variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem solution {T : HermitianTC H} {p : I → ℝ} {e : I → H}
    (he : Orthonormal ℂ e) (hs : HasSum (fun i => p i • rankOneHermitian (e i)) T) (i : I) :
    operator T (e i) = (p i : ℂ) • e i := by
  classical
  have h := (ContinuousLinearMap.apply ℂ H (e i)).hasSum (operatorCLM.hasSum hs)
  change HasSum (fun j => operator (p j • rankOneHermitian (e j)) (e i)) (operator T (e i)) at h
  have hj (j : I) : operator (p j • rankOneHermitian (e j)) (e i) =
      if j = i then (p i : ℂ) • e i else 0 := by
    rw [map_smul, rankOneHermitian_operator]
    change (p j : ℂ) • (inner ℂ (e j) (e i) • e j) = _
    rw [(orthonormal_iff_ite.mp he) j i]
    by_cases hji : j = i
    · subst j; simp
    · simp [hji]
  simp only [hj] at h
  exact h.unique (hasSum_ite_eq i _)
