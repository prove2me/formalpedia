-- Prove2me | solution 1 for GlobalTheory.CxTowerTwo.first_diagonal_phase_mem_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:20:55.735445+00:00
-- url     : https://prove2.me/submissions/622f81d0-1deb-4644-a901-b996cc92b54f

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_1b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerComplexLiftAndExtensionLemmasStatement
import Definitions.hex_61.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveRestrictionFourTermComplexOfExhaustion
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory GlobalTheory.CxCoh
open GlobalTheory GlobalTheory.CxTowerTwo
universe u u'
variable {C₁ : Type u} [Category.{0} C₁] {C₂ : Type u'} [Category.{0} C₂]
namespace GlobalTheory.CxTowerTwo
theorem _root_.solution (K : Cx C₁) (c : K.T1) : K.D1 c ∈ K.Z2 := by
  refine ⟨fun T T' T'' T''' φ ψ χ ↦ ?_, fun T T' T'' φ ψ ↦ ?_, fun T T' φ ↦ ?_, fun T ↦ ?_⟩
  · simp [Cx.D1, Coef.map_comp, map_sub, map_add]; abel
  · simp [Cx.D1, Coef.map_comp, map_sub, map_add, Cx.diffZero_natural]; abel
  · simp [Cx.D1, map_sub, Cx.diffOne_natural, Cx.diffOne_diffZero]
  · simp [Cx.D1, Cx.diffTwo_comp_diffOne]
end GlobalTheory.CxTowerTwo
