-- Prove2me | Theorems.hex_26.hex_52.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_Main_act_cpt_val
-- name    : PositivityTheory.Rg.Rs.InducedTensorMap.Main.act_cpt_val
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T22:55:17.504672+00:00
-- url     : https://prove2.me/theorems/265273e6-afdf-51b0-97ee-748c318710eb
-- title:
--   Main: act cpt val
-- statement:
--   The Main construction uses the act cpt val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PIndMap.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PIndMap.lean#L21-L25

import Definitions.hex_25.hex_e7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PIndMapF
import Definitions.hex_b0.hex_b8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PIndMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs
open PositivityTheory.Rg.Rs.InducedTensorMap PositivityTheory.Rg.Rs.InducedTensorMap.Main
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem PositivityTheory.Rg.Rs.InducedTensorMap.Main.act_cpt_val {a : ℕ} (k : Kinf E a) (F : Sm E a) :
    (act (.cpt k) F).1 = fun y => F.1 (y * cf a k 1) := by sorry
