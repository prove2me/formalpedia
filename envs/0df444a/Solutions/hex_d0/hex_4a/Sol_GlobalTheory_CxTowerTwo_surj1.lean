-- Prove2me | solution 1 for GlobalTheory.CxTowerTwo.surj1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:22:02.446848+00:00
-- url     : https://prove2.me/submissions/aaffdb23-4adc-4bce-8f62-6e8cdd23e940

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_1b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerComplexLiftAndExtensionLemmasStatement
import Definitions.hex_61.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveRestrictionFourTermComplexOfExhaustion
import Theorems.hex_33.hex_5d.Thm_GlobalTheory_CxTowerTwo_h1_mk
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_3a.hex_53.Thm_GlobalTheory_CechDR_Hyp1_mk_surjective
import Theorems.hex_80.hex_54.Thm_GlobalTheory_CechDR_Hyp2_mk_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory GlobalTheory.CxCoh
open GlobalTheory GlobalTheory.CxTowerTwo
universe u u'
variable {C₁ : Type u} [Category.{0} C₁] {C₂ : Type u'} [Category.{0} C₂]
variable {K : Cx C₁} {K' : Cx C₂} (m : CxMap K K')
namespace GlobalTheory.CxTowerTwo
theorem _root_.solution (h : Function.Surjective m.h1) (y : K'.T1) (hy : y ∈ K'.Z1) :
    ∃ x ∈ K.Z1, ∃ w, y = m.p1 x + K'.D0 w := by
  obtain ⟨q, hq⟩ := h (QuotientAddGroup.mk ⟨y, hy⟩)
  obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
  rw [h1_mk, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range] at hq
  obtain ⟨w, hw⟩ := hq
  refine ⟨x, hx, w, ?_⟩
  have e : K'.D0 w = -m.p1 x + y := hw
  rw [e]; abel
end GlobalTheory.CxTowerTwo
