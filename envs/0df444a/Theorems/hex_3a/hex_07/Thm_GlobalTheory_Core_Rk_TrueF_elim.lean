-- Prove2me | Theorems.hex_3a.hex_07.Thm_GlobalTheory_Core_Rk_TrueF_elim
-- name    : GlobalTheory.Core.Rk.TrueF.elim
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T09:33:54.861459+00:00
-- url     : https://prove2.me/theorems/3a0732dd-b0e4-5378-a8f3-429b4ec4c075
-- title:
--   True F: elim
-- statement:
--   The True F construction uses the elim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/IsScaleWithBoundedGamma.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/IsScaleWithBoundedGamma.lean#L20-L24

import Mathlib
import Definitions.hex_cb.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_NotInhAbsOfGamLe
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
import Definitions.hex_57.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsScaleWithBoundedGamma
import Theorems.hex_ce.hex_e1.Thm_GlobalTheory_Core_Rk_TrueD_elim
import Theorems.hex_85.hex_91.Thm_GlobalTheory_Core_Rk_TrueE_elim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open GlobalTheory.Mem GlobalTheory.Mem.Col2

theorem GlobalTheory.Core.Rk.TrueF.elim {Q : D7 → Prop}
    (h : ∀ (B : Base) (X : PreX B.toPre) (I : TC B X) (l : I.Laws) (Z : TC.Later B (I.cols l)) (w : World I l Z),
      I.IsTw → IdE w.S.X → Q (I.rec7 l Z)) {D : D7} (hD : TrueF D) : Q D := by sorry
