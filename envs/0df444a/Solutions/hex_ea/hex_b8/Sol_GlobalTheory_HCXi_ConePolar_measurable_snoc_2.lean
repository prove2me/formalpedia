-- Prove2me | solution 2 for GlobalTheory.HCXi.ConePolar.measurable_snoc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:43:12.921514+00:00
-- url     : https://prove2.me/submissions/d8e727c9-7761-4196-96be-9f7e47f98644

import Mathlib
import Definitions.hex_16.hex_77.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsKMeas
import Definitions.hex_ca.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_LintegralHyperboloidFibration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 GlobalTheory.HCXi
open scoped ENNReal ComplexOrder
open GlobalTheory GlobalTheory.HCXi GlobalTheory.HCXi.ConePolar
theorem solution (k : ℕ) :
    Measurable fun q : (Fin k → ℂ) × ℂ => (Fin.snoc (α := fun _ => ℂ) q.1 q.2 : Fin (k + 1) → ℂ) := by 
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const
