-- Prove2me | solution 1 for GlobalTheory.CxTowerTwo.inj2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:23:30.136802+00:00
-- url     : https://prove2.me/submissions/0af4af6b-04d1-4b2c-97f0-5c7c1e18539d

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_1b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerComplexLiftAndExtensionLemmasStatement
import Definitions.hex_61.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveRestrictionFourTermComplexOfExhaustion
import Theorems.hex_d3.hex_f8.Thm_GlobalTheory_CxTowerTwo_h2_mk
import Theorems.hex_16.hex_39.Thm_GlobalTheory_CxTowerTwo_h2_mk_eq_zero_iff_exists_d1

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
theorem _root_.solution (h : Function.Injective m.h2) (x : K.T2) (hx : x ∈ K.Z2) (w : K'.T1)
    (hw : m.p2 x = K'.D1 w) : ∃ v, K.D1 v = x := by
  have e : m.h2 (QuotientAddGroup.mk ⟨x, hx⟩) = m.h2 0 := by
    rw [map_zero, h2_mk, h2_mk_eq_zero_iff_exists_d1]; exact ⟨w, hw.symm⟩
  exact (h2_mk_eq_zero_iff_exists_d1 _).1 (h e)
end GlobalTheory.CxTowerTwo
