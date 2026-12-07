-- Prove2me | solution 2 for GlobalTheory.SteinFibre.mem_under_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:46:42.267682+00:00
-- url     : https://prove2.me/submissions/a406ae86-e03f-4676-a4ce-9c076a5c89cf

import Mathlib
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_CoeNonzeroLocusCanonicalEqComplRange
import Definitions.hex_52.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdEqZeroOfUnderEqBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open GlobalTheory GlobalTheory.SteinFibre
theorem solution {X : Scheme.{0}} (z : X) (a : Γ(X, ⊤)) :
    a ∈ under z ↔ ¬ IsUnit (X.presheaf.germ ⊤ z trivial a) := by 
  exact Iff.rfl
