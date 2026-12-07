-- Prove2me | Theorems.hex_37.hex_71.Thm_PositivityTheory_Rg_BcB_CG_actLin2
-- name    : PositivityTheory.Rg.BcB.CG.actLin2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:59:45.480159+00:00
-- url     : https://prove2.me/theorems/3771a823-c8df-5993-bbc8-3a98ff8d8f0f
-- title:
--   CG: act Lin2
-- statement:
--   The CG construction uses the act Lin2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/ActHcsSlice.lean#L114-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/ActHcsSlice.lean#L114-L121

import Definitions.hex_46.hex_0d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PActPi
import Definitions.hex_a3.hex_20.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PActLoc
import Definitions.hex_b6.hex_b9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PActEq
import Definitions.hex_11.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_ActHcsSlice
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf finH)
open PositivityTheory.RgBcC.Bridge (along)
open scoped Classical
attribute [local instance] PositivityTheory.Rg.BcB.E.borelH
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG

theorem PositivityTheory.Rg.BcB.CG.actLin2 {Y Z J : Type} [Fintype Z] [Fintype J] [MeasurableSpace Y] (μ : Measure Y) (c : Z → ℂ) (d : J → ℂ)
    (g : Z → J → Y → ℂ) (hg : ∀ z j, Integrable (g z j) μ) :
    ∫ y, ∑ z, c z * ∑ j, d j * g z j y ∂μ = ∑ z, c z * ∑ j, d j * ∫ y, g z j y ∂μ := by sorry
