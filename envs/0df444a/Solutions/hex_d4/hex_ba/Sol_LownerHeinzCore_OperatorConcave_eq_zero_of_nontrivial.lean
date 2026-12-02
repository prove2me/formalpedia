-- Prove2me | solution 1 for LownerHeinzCore.OperatorConcave.eq_zero_of_nontrivial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:37:03.50866+00:00
-- url     : https://prove2.me/submissions/666eac35-757c-45a7-ba3c-4c0668f5b226

import Definitions.hex_92.hex_de.Def_Quantum_TraceInequality_LownerHeinzTheorem
import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_7d.hex_8b.Def_Quantum_TraceInequality_LownerHeinz_GlobalDegeneracy
import Theorems.hex_41.hex_c7.Thm_LownerHeinzCore_OperatorConvex_eq_zero_of_nontrivial

set_option autoImplicit true
open CFC
open LownerHeinzCore
universe u
open scoped ComplexOrder
namespace LownerHeinzCore
namespace OperatorConcave
theorem _root_.solution
    {𝓐 : Type u} [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐] [Nontrivial 𝓐]
    {f : ℝ → ℝ} (hf : OperatorConcave (𝓐 := 𝓐) f) : ∀ x, f x = 0 := by
  intro x
  have h := OperatorConvex.eq_zero_of_nontrivial hf x
  exact neg_eq_zero.mp h
end OperatorConcave
end LownerHeinzCore
