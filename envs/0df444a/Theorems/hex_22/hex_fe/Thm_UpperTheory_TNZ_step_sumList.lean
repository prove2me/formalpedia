-- Prove2me | Theorems.hex_22.hex_fe.Thm_UpperTheory_TNZ_step_sumList
-- name    : UpperTheory.TNZ.step_sumList
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T09:59:05.739567+00:00
-- url     : https://prove2.me/theorems/22fe5e6a-100e-517e-a77f-c930fa990789
-- title:
--   TNZ: step sum List
-- statement:
--   The TNZ construction uses the step sum List property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSumList.lean#L53-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSumList.lean#L53-L64

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
import Definitions.hex_e5.hex_90.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSumList
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open UpperTheory UpperTheory.TNZ
open P_sumList

theorem UpperTheory.TNZ.step_sumList : SumOverListProp := by sorry
