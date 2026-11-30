-- Prove2me | Theorems.hex_1a.hex_0b.Thm_Formalism_LFunctionChainParameters_WeightedSlopeBounds_Vvar_bound5
-- name    : Formalism.LFunctionChainParameters.WeightedSlopeBounds.Vvar_bound5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T09:49:40.602911+00:00
-- url     : https://prove2.me/theorems/1a0ba8d1-82ed-40df-aa6c-117c242ee913
-- title:
--   Weighted Slope Bounds: Vvar bound5
-- statement:
--   The Weighted Slope Bounds construction uses the Vvar bound5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SizeWindowBrackets/ChainSlopeWindows/LevelOfCongruence.lean#L68-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SizeWindowBrackets/ChainSlopeWindows/LevelOfCongruence.lean#L68-L79

import Definitions.hex_2f.hex_d5.Def_Formalism_SizeWindowBrackets_QuotientSlopeBoundsWith
import Definitions.hex_1f.hex_dd.Def_Formalism_RankGapBounds_RankGapProofs_WeightedMeanData
import Definitions.hex_d0.hex_bd.Def_Formalism_RankGapBounds_RankGapProofs_UniformMeanTopLine
import Definitions.hex_60.hex_fb.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LevelOfCongruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Real
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.WeightedSlopeBounds
open Formalism.RankGapBounds.WeightedMeanData
noncomputable section
variable {U0 : Type} [Fintype U0] {W : U0 → Type} [∀ u0, Fintype (W u0)]
  [∀ u0, Nonempty (W u0)] {Top : Type} [Fintype Top] {m f : ℕ}
variable (D : Data U0 W Top m f) (C : Consts) (Xpp : ℝ)

theorem Formalism.LFunctionChainParameters.WeightedSlopeBounds.Vvar_bound5 (hS : D.HidaSetting C) (hE : EComp5 D C) (hH : D.HComp C) (hCount : Count5 D C)
    (u0 : U0) (u u' : W u0) :
    (-D.Ee u0 u - D.h u0 u) - (-D.Ee u0 u' - D.h u0 u') ≤ D.Vvar C := by sorry
