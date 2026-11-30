-- Prove2me | Theorems.hex_18.hex_d8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DescentConstants_Choice_x_ge_eps
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.DescentConstants.Choice.x_ge_eps
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:38:55.591871+00:00
-- url     : https://prove2.me/theorems/18d8523c-e557-530b-97fd-290db3fd5fbd
-- title:
--   Choice: x ge eps
-- statement:
--   The Choice construction uses the x ge eps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/DescentConstants.lean#L363-L368
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/DescentConstants.lean#L363-L368

import Mathlib
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_80.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TableDegreeElevenProduct
import Definitions.hex_5a.hex_7c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_DescentConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.DescentConstants
open Formalism.BasicNotions Formalism.MainNotions Finset
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (Q : ParamsT D L P)

theorem GlobalTheory.IndefiniteRowSideFullHecke.DescentConstants.Choice.x_ge_eps {Q : ParamsT D L P} {j : ℕ} (h : Choice Q j) :
    2 * L.sc.x ^ (L.sc.ez / 7) ≤ L.sc.x ^ (L.sc.eps / 6) ∧
      2 * (L.Ct + 4) * Real.log L.sc.x + 6 ≤ L.sc.x ^ ((L.sc.eps : ℝ) / 6) := by sorry
