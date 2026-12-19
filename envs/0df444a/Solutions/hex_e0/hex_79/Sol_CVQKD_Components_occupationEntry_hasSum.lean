-- Prove2me | solution 1 for CVQKD.Components.occupationEntry_hasSum
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:33:33.332814+00:00
-- url     : https://prove2.me/submissions/73238608-dcae-4e5f-8e4b-b603c26db0ac

import Definitions.hex_ae.hex_33.Def_CVQKD_Components_FiniteColumnProducts
import Definitions.hex_23.hex_58.Def_CVQKD_Components_FiniteCopyCoordinates
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap

noncomputable section

/-! Finite products of actual one-copy column series. Positive count integrals
provide genuine trace-norm convergence without trace-class completeness. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical
open MeasureTheory
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem solution {I M : Type*} [DecidableEq M]
    {v : I → Space M} {T : HermitianTC (Space M)}
    (hs : HasSum (fun i => rankOneHermitian (v i)) T) (a b : Occupation M) :
    HasSum (fun i => conj (v i b) * v i a) (operator T (occupationKet b) a) := by
  have h := (lp.evalCLM ℂ (fun _ : Occupation M => ℂ) 2 a).hasSum
    ((ContinuousLinearMap.apply ℂ (Space M) (occupationKet b)).hasSum (operatorCLM.hasSum hs))
  change HasSum (fun i => operator (rankOneHermitian (v i)) (occupationKet b) a)
    (operator T (occupationKet b) a) at h
  have he (i : I) : operator (rankOneHermitian (v i)) (occupationKet b) a =
      conj (v i b) * v i a := by
    rw [rankOneHermitian_operator, InnerProductSpace.rankOne_apply]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rw [← inner_conj_symm (v i) (occupationKet b), occupationKet_inner_vector]
  simpa only [he] using h
