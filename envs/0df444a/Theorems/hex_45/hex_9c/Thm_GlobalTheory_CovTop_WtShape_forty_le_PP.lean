-- Prove2me | Theorems.hex_45.hex_9c.Thm_GlobalTheory_CovTop_WtShape_forty_le_PP
-- name    : GlobalTheory.CovTop.WtShape.forty_le_PP
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-11T05:08:37.326985+00:00
-- url     : https://prove2.me/theorems/459c0530-ea75-51e8-b3de-5df2e29fe469
-- title:
--   Wt Shape: forty le PP
-- statement:
--   The Wt Shape construction uses the forty le PP property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EntRCloudSub.lean#L29-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EntRCloudSub.lean#L29-L29

import Mathlib
import Definitions.hex_4f.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuoIff
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_41.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParameterPrecisionLeLengthAndRank
import Definitions.hex_78.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EntRCloudSub
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Pj Formalism.IndefR.Links Formalism.IndefR.FWT
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.BigTop GlobalTheory.CovTop
open GlobalTheory GlobalTheory.CovTop GlobalTheory.CovTop.WtShape
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (T : ParamsT D L P)

theorem GlobalTheory.CovTop.WtShape.forty_le_PP : 40 ≤ T.PP := by sorry
