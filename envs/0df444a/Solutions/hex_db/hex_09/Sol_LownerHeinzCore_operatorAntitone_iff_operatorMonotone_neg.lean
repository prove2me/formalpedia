-- Prove2me | solution 1 for LownerHeinzCore.operatorAntitone_iff_operatorMonotone_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:40:40.480067+00:00
-- url     : https://prove2.me/submissions/3ac9cf6f-d451-4062-b78e-b5cffe51323c

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import Definitions.hex_19.hex_0e.Def_Quantum_TraceInequality_LownerHeinz_Defs

set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
omit [Nontrivial 𝓐]
namespace LownerHeinzCore
theorem _root_.solution (f : ℝ → ℝ) :
    OperatorAntitone (𝓐 := 𝓐) f ↔ OperatorMonotone (𝓐 := 𝓐) (fun x ↦ -f x) := by
  constructor
  · intro h A B hA0 hB0 hBA
    simpa [cfcR, cfc_neg] using neg_le_neg (h hA0 hB0 hBA)
  · intro h A B hA0 hB0 hBA
    have h' : -cfcR f B ≤ -cfcR f A := by simpa [cfcR, cfc_neg] using h hA0 hB0 hBA
    exact neg_le_neg_iff.mp h'
end LownerHeinzCore
