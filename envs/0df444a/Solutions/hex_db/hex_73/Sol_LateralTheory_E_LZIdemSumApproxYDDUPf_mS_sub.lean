-- Prove2me | solution 1 for LateralTheory.E.LZIdemSumApproxYDDUPf.mS_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:28:07.071418+00:00
-- url     : https://prove2.me/submissions/d1e27322-f927-4e12-8199-3a22073b230a

import Definitions.hex_23.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_LZIdemSumApprox
import Definitions.hex_27.hex_39.Def_Development_EtaleCohomology_EtaleSheaves_LZIdemSumApproxYDDUPf
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open LateralTheory.E.StandardEtaleChartsIdempotentGluing Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.LZIdemSumApproxYDDUPf
variable {A K : Type} [CommRing A] [IsLocalRing A] [Field K] [Algebra A K]
variable {A' : Type} [CommRing A'] [Algebra A' K] (φ : A' →+* A) (h : algebraMap A' K = (algebraMap A K).comp φ)
include h
namespace LateralTheory.E.LZIdemSumApproxYDDUPf
theorem _root_.solution [IsLocalRing A']
    (hmax : ∀ a' ∈ IsLocalRing.maximalIdeal A', φ a' ∈ IsLocalRing.maximalIdeal A)
    (B' : Subalgebra A' K) (B : Subalgebra A K) (hsub : ∀ x ∈ B', x ∈ B) : ∀ x ∈ mS B', x ∈ mS B := by
  intro x hx
  have hx' : x ∈ IsLocalRing.maximalIdeal A' • Subalgebra.toSubmodule B' := hx
  show x ∈ IsLocalRing.maximalIdeal A • Subalgebra.toSubmodule B
  refine Submodule.smul_induction_on hx' ?_ ?_
  · intro a ha n hn
    have e : (a • n : K) = (φ a) • n := by simp only [Algebra.smul_def, h, RingHom.comp_apply]
    rw [e]
    exact Submodule.smul_mem_smul (hmax a ha) (hsub n hn)
  · intro x y hx hy
    exact add_mem hx hy
end LateralTheory.E.LZIdemSumApproxYDDUPf
