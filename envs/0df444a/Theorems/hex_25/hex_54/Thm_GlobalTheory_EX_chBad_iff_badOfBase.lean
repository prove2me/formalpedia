-- Prove2me | Theorems.hex_25.hex_54.Thm_GlobalTheory_EX_chBad_iff_badOfBase
-- name    : GlobalTheory.EX.chBad_iff_badOfBase
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:56:57.467989+00:00
-- url     : https://prove2.me/theorems/2554d78c-2dcd-56f7-8f39-23337e6697b3
-- title:
--   EX: ch Bad iff bad Of Base
-- statement:
--   The EX construction uses the ch Bad iff bad Of Base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/BadCharacterBound.lean#L27-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/BadCharacterBound.lean#L27-L34

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_d4.hex_41.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_BadCharacterBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory NumberField

theorem GlobalTheory.EX.chBad_iff_badOfBase {D : D7} {L : SizeData₂ D} (X : G.Inst D L) (hX : ∀ h t, X.bs h t = Arith.bsH h t) (Cb : ℝ) :
    ChBad_at X Cb ↔ BadOfBase (baseOf L.sc 0 0 D.host) (G.hP D) Cb := by sorry
