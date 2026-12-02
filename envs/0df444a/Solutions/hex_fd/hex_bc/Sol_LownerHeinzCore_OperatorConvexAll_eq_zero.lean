-- Prove2me | solution 1 for LownerHeinzCore.OperatorConvexAll.eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T01:00:30.356396+00:00
-- url     : https://prove2.me/submissions/7da10613-a324-43dc-b7d1-1512550ca7df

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
namespace OperatorConvexAll
theorem _root_.solution {f : ℝ → ℝ} (hf : OperatorConvexAll.{u} f) : f = 0 := by
  exact funext (OperatorConvex.eq_zero_of_nontrivial
    (𝓐 := EuclideanSpace ℂ (ULift.{u} Unit) →L[ℂ] EuclideanSpace ℂ (ULift.{u} Unit)) hf)
end OperatorConvexAll
end LownerHeinzCore
