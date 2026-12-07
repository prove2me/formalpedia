-- Prove2me | solution 2 for GlobalTheory.Fc.codeUpF_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:08:16.746334+00:00
-- url     : https://prove2.me/submissions/9d67975d-b2fc-4fea-a816-a0e4cdf6be93

import Mathlib
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_8d.hex_44.Def_Formalism_SharpRestriction_DesignExistsOfChoices
import Definitions.hex_7a.hex_57.Def_Formalism_SharpRestriction_SmoothDesignExistence_DesignExistsDes
import Definitions.hex_97.hex_f7.Def_Formalism_SharpRestriction_PageFix
import Definitions.hex_4b.hex_3c.Def_Formalism_SharpRestriction_Divisibility_SmallFirstModulusBelowScale
import Definitions.hex_a3.hex_ce.Def_Formalism_SharpRestriction_GlobalSchurBounds_WeightVectorSmallSharesEight
import Definitions.hex_d5.hex_af.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PageDutiesOfClassSeven
import Definitions.hex_c8.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WorkingClassesFrozen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk GlobalTheory.EX GlobalTheory.Fc
open GlobalTheory GlobalTheory.Fc
theorem solution {eps : ℝ} (Fm : FamP eps) (C0 CH : ℝ) : DC.CodeUpF Fm C0 CH ↔ Formalism.MainNotions.CodeUpF Fm C0 CH := by 
  exact Iff.rfl
