-- Prove2me | Theorems.hex_3d.hex_ab.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_Main_act_fin_val
-- name    : PositivityTheory.Rg.Rs.InducedTensorMap.Main.act_fin_val
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T22:56:42.253103+00:00
-- url     : https://prove2.me/theorems/3dab4b33-59cd-5cbc-9ca2-20bc9add55c9
-- title:
--   Main: act fin val
-- statement:
--   The Main construction uses the act fin val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PIndMap.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PIndMap.lean#L15-L19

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

theorem PositivityTheory.Rg.Rs.InducedTensorMap.Main.act_fin_val {a : ℕ} (g : GL (Fin a) (Af E)) (F : Sm E a) :
    (act (.fin g) F).1 = fun y => F.1 (y * cf a 1 g) := by sorry
