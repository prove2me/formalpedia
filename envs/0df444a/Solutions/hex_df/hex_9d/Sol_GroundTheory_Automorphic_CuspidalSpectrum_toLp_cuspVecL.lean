-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.toLp_cuspVecL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:19:16.262048+00:00
-- url     : https://prove2.me/submissions/188d933d-18e0-4e4f-98f2-c208cae4d914

import Mathlib
import Definitions.hex_70.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsAreCuspForms
import Definitions.hex_e9.hex_3d.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCuspSplit
import Definitions.hex_76.hex_75.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspFinite
import Definitions.hex_b3.hex_74.Def_GroundTheory_AutomorphicForms_L2LocalComponents_CuspSmooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm Reduction RightCosetSpace UnitaryAdmissible
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.CuspidalSpectrum
private theorem p2mOriginalCandidate (φ : cuspForms K n) :
    toLp μ (cuspVecL μ φ) = ((cuspToL2 μ φ : cuspidalL2 μ) : Lp ℂ 2 (quotientMeasure Γ₁ μ)) := rfl

private abbrev p2mClaim.{p2mu_1} : Prop := type_of% (@p2mOriginalCandidate.{p2mu_1})
theorem _root_.solution.{p2mu_1} : p2mClaim.{p2mu_1} := @p2mOriginalCandidate.{p2mu_1}

end GroundTheory.Automorphic.CuspidalSpectrum
