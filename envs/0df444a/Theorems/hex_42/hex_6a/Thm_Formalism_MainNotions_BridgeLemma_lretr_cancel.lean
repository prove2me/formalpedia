-- Prove2me | Theorems.hex_42.hex_6a.Thm_Formalism_MainNotions_BridgeLemma_lretr_cancel
-- name    : Formalism.MainNotions.BridgeLemma.lretr_cancel
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:58:55.016132+00:00
-- url     : https://prove2.me/theorems/426a9154-4bd4-4b74-a0b2-9abb9096f91b
-- title:
--   Bridge Lemma: lretr cancel
-- statement:
--   The Bridge Lemma construction uses the lretr cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/LretrCancel.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/LretrCancel.lean#L19-L23

import Definitions.hex_ee.hex_cb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdLiftDef
import Definitions.hex_5c.hex_ba.Def_Lemmata_GeneralBFactRightAltForm_Imports
import Definitions.hex_31.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LretrCancel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat NumberField Module
variable {E : Type} [Field E] [NumberField E] {V : Type} [AddCommGroup V] [Module E V] [Module (𝓞 E) V]
  [IsScalarTower (𝓞 E) E V]

theorem Formalism.MainNotions.BridgeLemma.lretr_cancel (d : 𝓞 E) (hd : d ≠ 0) (x y : V) (h : d • x = d • y) : x = y := by sorry
