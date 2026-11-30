-- Prove2me | solution 1 for GlobalTheory.CxCoh.CxMap.cohomZero_pullback_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:38:18.925955+00:00
-- url     : https://prove2.me/submissions/1dc09ed5-c735-42e5-aa62-08a5ae344ee5

import Mathlib
import Definitions.hex_fc.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ComparisonMemCechHodgeFiltration
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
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
theorem _root_.solution (n : CxMap K' K'') (c : K.H0) : (m.comp n).h0 c = n.h0 (m.h0 c) := rfl
end GlobalTheory.CxCoh.CxMap
