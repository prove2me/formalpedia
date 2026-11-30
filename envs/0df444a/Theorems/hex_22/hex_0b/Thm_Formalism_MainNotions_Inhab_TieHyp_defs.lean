-- Prove2me | Theorems.hex_22.hex_0b.Thm_Formalism_MainNotions_Inhab_TieHyp_defs
-- name    : Formalism.MainNotions.Inhab.TieHyp.defs
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:00:35.194378+00:00
-- url     : https://prove2.me/theorems/220b6cc2-7a2c-599c-8493-1ae11262c4fa
-- title:
--   Tie Hyp: defs
-- statement:
--   The Tie Hyp construction uses the defs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/AsmKap.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/AsmKap.lean#L40-L43

import Definitions.hex_36.hex_ec.Def_Formalism_SharpRestriction_InertJacobiLevels_EtaSz
import Definitions.hex_b4.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_DefsInst
import Definitions.hex_ae.hex_78.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmKap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.G

theorem Formalism.MainNotions.Inhab.TieHyp.defs {D : D7} {gatT : GatTies D} {L0 : SizeData₂ D} {C : FC} {R : Ranks} {sc : Scale} {Sc : ℝ}
    (H : TieHyp gatT L0 (kapIOf R sc Sc C.GK) (epOf C.cX.Ce R sc)) (hR : D.R = R) (hsc : L0.sc = sc)
    (hSc : L0.Sc = Sc) (Λ : LatIn D) : EpDef (H.Gx C.GK C.Cr Λ) C.cX.Ce ∧ KapIDef (H.Gx C.GK C.Cr Λ) C.GK := by sorry
