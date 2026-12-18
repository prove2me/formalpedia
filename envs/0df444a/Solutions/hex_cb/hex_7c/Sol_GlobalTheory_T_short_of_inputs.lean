-- Prove2me | solution 1 for GlobalTheory.T.short_of_inputs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T04:01:13.872602+00:00
-- url     : https://prove2.me/submissions/1f38fa18-4402-4162-a03a-d89fb9d2b9d5

import Mathlib
import Definitions.hex_a7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortOfInputs
import Definitions.hex_b0.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BudgetAt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_4d.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EightDvdNCol
import Definitions.hex_4f.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuoIff
import Definitions.hex_cd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortOfInputsStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_0d.hex_56.Thm_GlobalTheory_CovHt_ShortPf_short
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_45.hex_f0.Thm_GlobalTheory_SW_MinkowskiProductBounds_short
import Theorems.hex_01.hex_f2.Thm_GlobalTheory_ZH_ClosedImm_Alone_short
import Theorems.hex_eb.hex_bd.Thm_GlobalTheory_ZH_FibTorus_OnlyShort_short


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.BigTop GlobalTheory.CovHt
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Hypotheses2 → DeepGood → Size → FlatDeg → Short := by
  first | exact @GlobalTheory.CovHt.ShortPf.short | exact GlobalTheory.CovHt.ShortPf.short | (intros; apply GlobalTheory.CovHt.ShortPf.short <;> assumption)
end _root_.GlobalTheory.T
