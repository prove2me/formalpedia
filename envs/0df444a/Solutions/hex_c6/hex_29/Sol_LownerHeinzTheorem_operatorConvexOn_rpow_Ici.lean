-- Prove2me | solution 1 for LownerHeinzTheorem.operatorConvexOn_rpow_Ici
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:47:39.420891+00:00
-- url     : https://prove2.me/submissions/fce92da4-ee24-4d12-b568-658b6f09e255

import Definitions.hex_c3.hex_91.Def_Quantum_TraceInequality_LownerHeinzCore
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Definitions.hex_92.hex_de.Def_Quantum_TraceInequality_LownerHeinzTheorem
import Theorems.hex_10.hex_2f.Thm_LownerHeinzCore_Spectral_operatorConvexOn_rpow_Ici
import Theorems.hex_97.hex_6b.Thm_LownerHeinzCore_operatorConvexOn_rpow_Ici


set_option autoImplicit true
open LownerHeinzTheorem
universe u v
open CFC
variable {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [ContinuousFunctionalCalculus ℝ (ℋ →L[ℂ] ℋ) IsSelfAdjoint]
variable [Nontrivial (ℋ →L[ℂ] ℋ)]
attribute [local instance] LownerHeinzTheorem._p2m_local_instance_2d3004e482_31
attribute [local instance] LownerHeinzTheorem._p2m_local_instance_2d3004e482_35
omit [ContinuousFunctionalCalculus ℝ (ℋ →L[ℂ] ℋ) IsSelfAdjoint]
namespace LownerHeinzTheorem
theorem _root_.solution : ∀ p ∈ Set.Icc (1 : ℝ) 2,
    OperatorConvexOn (ℋ := ℋ) (Set.Ici (0 : ℝ)) (fun x ↦ x ^ p) := by
  intro p hp
  simpa using
    (LownerHeinzCore.operatorConvexOn_rpow_Ici
      (𝓐 := (ℋ →L[ℂ] ℋ)) p hp)
end LownerHeinzTheorem
