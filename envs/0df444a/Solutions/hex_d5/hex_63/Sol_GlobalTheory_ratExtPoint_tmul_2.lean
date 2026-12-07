-- Prove2me | solution 2 for GlobalTheory.ratExtPoint_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:07:27.574978+00:00
-- url     : https://prove2.me/submissions/2004cfab-6347-4e7d-8621-060bf70da6f4

import Mathlib
import Definitions.hex_2f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalMaximumPrincipleWeightFiniteMvPolynomialStatement
import Definitions.hex_d4.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalMaxPrincipleWeightedFiniteTypeInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory
theorem solution {B : Type} [CommRing B] (x : B →+* ℂ) (q : ℚ) (b : B) :
    ratExtPoint x (q ⊗ₜ[ℤ] b) = (q : ℂ) * x b := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
