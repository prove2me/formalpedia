-- Prove2me | solution 1 for LownerHeinzCore.OperatorConvexOn.mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:39:16.632166+00:00
-- url     : https://prove2.me/submissions/f4132088-3401-4f29-b8b8-be376ca3831c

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
omit [StarOrderedRing 𝓐] [Nontrivial 𝓐]
namespace LownerHeinzCore
namespace OperatorConvexOn
theorem _root_.solution {s t : Set ℝ} {f : ℝ → ℝ}
    (h : OperatorConvexOn (𝓐 := 𝓐) t f) (hst : s ⊆ t) :
    OperatorConvexOn (𝓐 := 𝓐) s f :=
  fun _ _ _ hA hB ht0 ht1 hsA hsB ↦ h hA hB ht0 ht1 (hsA.trans hst) (hsB.trans hst)
end OperatorConvexOn
end LownerHeinzCore
