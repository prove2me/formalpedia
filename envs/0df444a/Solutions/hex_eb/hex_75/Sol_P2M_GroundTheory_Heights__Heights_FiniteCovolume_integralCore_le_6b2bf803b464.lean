-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_integralCore_le_6b2bf803b464
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:34:21.852605+00:00
-- url     : https://prove2.me/submissions/12cfad77-71ea-4e8b-a87a-9b3a09ee0b78

import Mathlib
import Definitions.hex_bc.hex_da.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_AdelicLattice
import Definitions.hex_80.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_CoreLatticeEqOfMemCoreStabilizer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open Module Matrix TensorProduct Topology NumberField IsDedekindDomain GroundTheory.Automorphic
  GroundTheory.Global
attribute [local instance] tensorTopology finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [Field E] [NumberField E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] (b : Basis κ K E)
namespace GroundTheory.Heights₂.Heights.FiniteCovolume
theorem _root_.solution : integralCore ι b ≤ stdSub ι b := by
  intro u hu
  have := hu 1
  rwa [RingOfIntegers.coe_eq_algebraMap, map_one, ← Algebra.TensorProduct.one_def, one_smul] at this
end GroundTheory.Heights₂.Heights.FiniteCovolume
