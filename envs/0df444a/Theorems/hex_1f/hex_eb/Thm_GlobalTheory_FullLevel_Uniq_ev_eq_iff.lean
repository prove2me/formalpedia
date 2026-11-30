-- Prove2me | Theorems.hex_1f.hex_eb.Thm_GlobalTheory_FullLevel_Uniq_ev_eq_iff
-- name    : GlobalTheory.FullLevel.Uniq.ev_eq_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T20:34:09.306258+00:00
-- url     : https://prove2.me/theorems/1feb6fdb-cce5-4b13-bc42-11feb731d0e7
-- title:
--   Uniq: ev eq iff
-- statement:
--   The Uniq construction uses the ev eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFullSymplecticLevelStructureUniqueOfLevels.lean#L63-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFullSymplecticLevelStructureUniqueOfLevels.lean#L63-L67

import Mathlib
import Definitions.hex_58.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSympLevel
import Definitions.hex_78.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFullSymplecticLevelStructureUniqueOfLevels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo.Tor NumberField GlobalTheory.FullLevel
open GlobalTheory GlobalTheory.FullLevel GlobalTheory.FullLevel.Uniq
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
variable {k : Type} [Field k] {Q : Type} [Group Q] {act : 𝓞 E → Q → Q} {e : ℕ → Q → Q → kˣ → Prop}
  {N : ℕ} {z : kˣ} {ev : D.La → Q}

theorem GlobalTheory.FullLevel.Uniq.ev_eq_iff (h : IsSympLevel D act e N z ev) (x y : D.La) : ev x = ev y ↔ ∃ b, x - y = N • b := by sorry
