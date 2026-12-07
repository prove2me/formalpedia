-- Prove2me | solution 2 for GlobalTheory.UnitaryTheta.heis_formV
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:11:15.603621+00:00
-- url     : https://prove2.me/submissions/38351301-9aa1-4879-a3cb-4214acf52ff3

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_08.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsPosHermFormV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Complex
open scoped BigOperators ComplexConjugate Real
noncomputable section
open GlobalTheory GlobalTheory.UnitaryTheta
theorem solution (D : D7) (T : Tor D) {N N' : ℕ} (x : VC D N N') (G : VC D N N' → ℂ) :
    Heisenberg₂ (formV D T N N') x G = U D T x G := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
