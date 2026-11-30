-- Prove2me | solution 1 for LateralTheory.E.LZIdemSumApproxYDDUPf.list_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:27:52.066928+00:00
-- url     : https://prove2.me/submissions/88b59204-8210-40de-a4ea-6face247c242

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
theorem _root_.solution [IsLocalRing A'] (l : List (A × K)) (N : Submodule A' K)
    (h1 : ∀ p ∈ l, ∃ a' ∈ IsLocalRing.maximalIdeal A', φ a' = p.1) (h2 : ∀ p ∈ l, p.2 ∈ N) :
    (l.map fun p => p.1 • p.2).sum ∈ IsLocalRing.maximalIdeal A' • N := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons]
    refine add_mem ?_ (ih (fun q hq => h1 q (by simp [hq])) (fun q hq => h2 q (by simp [hq])))
    obtain ⟨a', ha', hp⟩ := h1 p (by simp)
    have e : (φ a' • p.2 : K) = a' • p.2 := by simp only [Algebra.smul_def, h, RingHom.comp_apply]
    rw [← hp, e]
    exact Submodule.smul_mem_smul ha' (h2 p (by simp))
end LateralTheory.E.LZIdemSumApproxYDDUPf
