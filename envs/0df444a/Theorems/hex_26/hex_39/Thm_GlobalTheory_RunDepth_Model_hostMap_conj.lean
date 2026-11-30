-- Prove2me | Theorems.hex_26.hex_39.Thm_GlobalTheory_RunDepth_Model_hostMap_conj
-- name    : GlobalTheory.RunDepth.Model.hostMap_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:09:40.169384+00:00
-- url     : https://prove2.me/theorems/2639631f-43c2-5d7a-97dc-8bbabb15aa60
-- title:
--   Model: host Map conj
-- statement:
--   The Model construction uses the host Map conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Jets/NotRunTiesZeroSteps.lean#L173-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Jets/NotRunTiesZeroSteps.lean#L173-L178

import Mathlib
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmQuadraticFormEqAlternatingForm
import Definitions.hex_f9.hex_69.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GaugeUniqC
import Definitions.hex_5e.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Jets_NotRunTiesZeroSteps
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
open GlobalTheory GlobalTheory.RunDepth GlobalTheory.RunDepth.Model
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
variable {D : D7} {L : SizeData₂ D} {Pm : ParameterChoice' D L}

theorem GlobalTheory.RunDepth.Model.hostMap_conj (T : Core D) (a : 𝓞 D.host.E) : star (hostMap D a) = hostMap D (T.Q.H.bar a) := by sorry
