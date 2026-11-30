-- Prove2me | solution 1 for GlobalTheory.CxCoh.CxMap.cohomOne_pullback_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:38:46.383549+00:00
-- url     : https://prove2.me/submissions/c1b7d2d4-732e-46f1-b0b2-22aef8ab67a6

import Mathlib
import Definitions.hex_fc.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ComparisonMemCechHodgeFiltration
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_3a.hex_53.Thm_GlobalTheory_CechDR_Hyp1_mk_surjective
import Theorems.hex_80.hex_54.Thm_GlobalTheory_CechDR_Hyp2_mk_surjective
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp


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
open CategoryTheory
open GlobalTheory GlobalTheory.CxCoh
universe u u' u''
attribute [instance] Coef.grp
variable {C : Type u} [Category.{0} C] {C' : Type u'} [Category.{0} C'] {C'' : Type u''} [Category.{0} C'']
open GlobalTheory.CxCoh.CxMap
variable {K : Cx C} {K' : Cx C'} {K'' : Cx C''} (m : CxMap K K')
namespace GlobalTheory.CxCoh.CxMap
theorem _root_.solution (n : CxMap K' K'') (c : K.H1) : (m.comp n).h1 c = n.h1 (m.h1 c) := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective c; rfl
end GlobalTheory.CxCoh.CxMap
