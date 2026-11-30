-- Prove2me | Theorems.hex_2f.hex_35.Thm_Formalism_MainNotions_N_Ln34_framepf_mem_span_X
-- name    : Formalism.MainNotions.N.Ln34.framepf_mem_span_X
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:32:02.227887+00:00
-- url     : https://prove2.me/theorems/2f356b24-dd9b-5e97-b635-3ca2d102d464
-- title:
--   Ln34: framepf mem span X
-- statement:
--   The Ln34 construction uses the framepf mem span X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfMat.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfMat.lean#L25-L27

import Definitions.hex_8e.hex_16.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrameAbs
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
import Definitions.hex_fe.hex_6e.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open PowerSeries DualFramesAlt.FrameAbs
variable {O : Type} [CommRing O] [IsDomain O] {d : ℕ}

theorem Formalism.MainNotions.N.Ln34.framepf_mem_span_X (a : PowerSeries O) :
    a ∈ Ideal.span {(X : PowerSeries O)} ↔ constantCoeff a = 0 := by sorry
