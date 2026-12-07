-- Prove2me | solution 2 for GlobalTheory.ScalRight.det_scalar_gl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:18:59.517401+00:00
-- url     : https://prove2.me/submissions/0482e6f2-25d3-464b-9ebe-bb836a2ce67b

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_6b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetCharacteristicPolynomialRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.ScalRight
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem solution {n : Type} [Fintype n] [DecidableEq n] (x : kˣ) :
    GeneralLinearGroup.det (GeneralLinearGroup.scalar n x) = x ^ Fintype.card n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
