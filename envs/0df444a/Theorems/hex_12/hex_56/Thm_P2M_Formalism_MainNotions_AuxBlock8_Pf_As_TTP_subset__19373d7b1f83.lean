-- Prove2me | Theorems.hex_12.hex_56.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_As_TTP_subset__19373d7b1f83
-- name    : P2M_Formalism_MainNotions_AuxBlock8_Pf_As_TTP_subset__19373d7b1f83
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:59:16.675607+00:00
-- url     : https://prove2.me/theorems/1256ac48-4c59-5ea5-bd31-6bf1bd52fef3
-- title:
--   P2 M Formalism Main Notions Aux Block8 Pf As TTP subset  19373d7b1f83: P2 M Formalism Main Notions Aux Block8 Pf As TTP subset  19373d7b1f83
-- statement:
--   The P2 M Formalism Main Notions Aux Block8 Pf As TTP subset  19373d7b1f83 construction uses the P2 M Formalism Main Notions Aux Block8 Pf As TTP subset  19373d7b1f83 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/GainBoundAllAddOneOfGainBoundAllRequired.lean#L333-L337
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/GainBoundAllAddOneOfGainBoundAllRequired.lean#L333-L337

import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_59.hex_1f.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_GainBoundAllAddOneOfGainBoundAllRequired
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.As
variable {D : D7} {L : SizeData₂ D}

theorem P2M_Formalism_MainNotions_AuxBlock8_Pf_As_TTP_subset__19373d7b1f83 (X : Inst D L) (K : Consts) (a b : HH D → ℤ) (p : ℕ) : TTP X K a b p ⊆ D.host.TT := by sorry

alias «Formalism».«MainNotions».«AuxBlock8».«Pf».«As».«TTP_subset₂» := P2M_Formalism_MainNotions_AuxBlock8_Pf_As_TTP_subset__19373d7b1f83
