-- Prove2me | solution 2 for GlobalTheory.CxCoh.CxMap.cohomZero_pullback_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:08:45.700832+00:00
-- url     : https://prove2.me/submissions/d478d4c4-ddab-4031-8fb8-7ad277727d9c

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
theorem solution (n : CxMap K' K'') (c : K.H0) : (m.comp n).h0 c = n.h0 (m.h0 c) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
