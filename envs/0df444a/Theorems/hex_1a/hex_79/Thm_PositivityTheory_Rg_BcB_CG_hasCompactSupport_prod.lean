-- Prove2me | Theorems.hex_1a.hex_79.Thm_PositivityTheory_Rg_BcB_CG_hasCompactSupport_prod
-- name    : PositivityTheory.Rg.BcB.CG.hasCompactSupport_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:11:07.032563+00:00
-- url     : https://prove2.me/theorems/1a79223a-b36f-5909-9711-769e47b846cf
-- title:
--   CG: has Compact Support prod
-- statement:
--   The CG construction uses the has Compact Support prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PRepro.lean#L45-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PRepro.lean#L45-L50

import Definitions.hex_c9.hex_16.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PReproA
import Definitions.hex_2a.hex_88.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PReproC
import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_a9.hex_7f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PRepro
import Theorems.hex_a3.hex_c2.Thm_PositivityTheory_Rg_BcB_CG_ReproA_hasCompactSupport_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem PositivityTheory.Rg.BcB.CG.hasCompactSupport_prod {ι X : Type} [Fintype ι] [TopologicalSpace X] [T2Space X] (a : ι → X → ℂ)
    (ha : ∀ i, HasCompactSupport (a i)) : HasCompactSupport fun t : ι → X => ∏ i, a i (t i) := by sorry
