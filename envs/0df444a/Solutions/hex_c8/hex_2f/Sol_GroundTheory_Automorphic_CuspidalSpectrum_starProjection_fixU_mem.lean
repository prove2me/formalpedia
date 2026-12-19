-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.starProjection_fixU_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T01:26:15.578316+00:00
-- url     : https://prove2.me/submissions/f5a95e7e-bb29-4809-9ded-b82d3fbf2e61

import Mathlib
import Definitions.hex_47.hex_48.Def_GroundTheory_AutomorphicForms_L2LocalComponents_NonEmptyOps
import Definitions.hex_19.hex_d5.Def_GroundTheory_AutomorphicForms_MultiplicityOne_ArchTypeExists
import Definitions.hex_4a.hex_b2.Def_GroundTheory_AutomorphicForms_L2LocalComponents_NonEmpty
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_89.hex_01.Thm_GroundTheory_Automorphic_UnitaryRep_isInvariant_iff_commute_starProjection


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm Reduction
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution {V : Submodule ℂ (CuspL2 μ)} (hVc : IsClosed (V : Set (CuspL2 μ)))
    (hV : (cuspRepT μ).IsInvariant V) (U : Subgroup (AdelicGLn.integralFiniteGL K n)) {x : CuspL2 μ}
    (hx : x ∈ V) : (fixU μ U).starProjection x ∈ V := by
  have : CompleteSpace V := hVc.completeSpace_coe
  set Q := V.starProjection
  set P := (fixU μ U).starProjection
  have hQ : ∀ g, Commute (cuspRepT μ g) Q := (UnitaryRep.isInvariant_iff_commute_starProjection V).1 hV
  have hQfix : ∀ y ∈ fixU μ U, Q y ∈ fixU μ U := by
    intro y hy u hu
    have := congrArg (fun T : CuspL2 μ →L[ℂ] CuspL2 μ => T y) (hQ (finOne K n u)).eq
    change cuspRepT μ (finOne K n u) (Q y) = Q (cuspRepT μ (finOne K n u) y) at this
    rw [this, hy u hu]
  have hPx : P x = Q (P x) := by
    refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hQfix _ (Submodule.starProjection_apply_mem _ _))
      fun w hw => ?_)
    have hxQ : x = Q x := (Submodule.starProjection_eq_self_iff.2 hx).symm
    have e : x - Q (P x) = Q (x - P x) := by rw [map_sub, ← hxQ]
    rw [e, Submodule.inner_starProjection_left_eq_right]
    exact Submodule.inner_left_of_mem_orthogonal (hQfix w hw)
      (Submodule.sub_starProjection_mem_orthogonal x)
  rw [hPx]
  exact Submodule.starProjection_apply_mem V _
end GroundTheory.Automorphic.CuspidalSpectrum
