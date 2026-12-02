-- Prove2me | Theorems.hex_16.hex_dc.Thm_GlobalTheory_Core_Rk_kerIncl_of
-- name    : GlobalTheory.Core.Rk.kerIncl_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T03:55:21.669914+00:00
-- url     : https://prove2.me/theorems/16dcb910-0f8f-437a-b03e-66df60d0d034
-- title:
--   Rk: ker Incl of
-- statement:
--   The Rk construction uses the ker Incl of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/UnfoldingConstantsPos.lean#L65-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/UnfoldingConstantsPos.lean#L65-L67

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
import Definitions.hex_cd.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_UnfoldingConstantsPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace
variable (D : D7) (u : D.what₂.Word)

theorem GlobalTheory.Core.Rk.kerIncl_of {Θ : Desc D u} (h : MIKer D u Θ) (h' : OntoP D u Θ) : KerIncl D u := by sorry
