-- Prove2me | solution 1 for GlobalTheory.T.exists_cuspForm_independent_translates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:03:47.013955+00:00
-- url     : https://prove2.me/submissions/ca770429-c983-447f-92b3-40509c705a3e

import Mathlib
import Definitions.hex_15.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspFormIndependentTranslates
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_SmallUnipotentElements
import Definitions.hex_f3.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspFormIndependentTranslatesStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_7d.hex_d0.Thm_GlobalTheory_TranslatesDet_independentTranslates


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds GlobalTheory.ShareOn
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], IndependentTranslates E := by
  first | exact @GlobalTheory.TranslatesDet.independentTranslates | exact GlobalTheory.TranslatesDet.independentTranslates | (intros; apply GlobalTheory.TranslatesDet.independentTranslates <;> assumption)
end _root_.GlobalTheory.T
