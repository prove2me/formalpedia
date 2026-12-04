-- Prove2me | Theorems.hex_12.hex_39.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Lim5_twists_shift
-- name    : PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5.twists_shift
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:00:25.304083+00:00
-- url     : https://prove2.me/theorems/1239d696-8d0e-5dd8-876c-0c1cf3eb886a
-- title:
--   Lim5: twists shift
-- statement:
--   The Lim5 construction uses the twists shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/TwistStripLimits/LengthTwistsOfStrip.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/TwistStripLimits/LengthTwistsOfStrip.lean#L22-L25

import Definitions.hex_28.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TwistStripLimits_BlockTypes
import Definitions.hex_71.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PProjA
import Definitions.hex_c4.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TwistStripLimits_LengthTwistsOfStrip
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_d8.hex_93.Thm_GlobalTheory_LGrp_IsRatIn_shift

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
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5.twists_shift (z : ℂ) {N : ℕ} (t : Tr E N) : (t.shift z).twists = t.twists.map (· + z) := by sorry
