-- Prove2me | Theorems.hex_30.hex_bc.Thm_PositivityTheory_Rg_Rs_JExpNegGlue_aT_comm
-- name    : PositivityTheory.Rg.Rs.JExpNegGlue.aT_comm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T22:56:56.19526+00:00
-- url     : https://prove2.me/theorems/30bce546-24df-5a8d-abab-b7ab17865cbd
-- title:
--   JExp Neg Glue: a T comm
-- statement:
--   The JExp Neg Glue construction uses the a T comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/ExponentialGluing/ExpNegGlueHolds.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/ExponentialGluing/ExpNegGlueHolds.lean#L17-L20

import Definitions.hex_a1.hex_27.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExponentialGluing_DecTranslate
import Definitions.hex_59.hex_3b.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExponentialGluing_ExpNegGlueHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.JExpNegGlue

theorem PositivityTheory.Rg.Rs.JExpNegGlue.aT_comm (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (N r : ℕ) (s t : ℝ) :
    aT E N r s * aT E N r t = aT E N r t * aT E N r s := by sorry
