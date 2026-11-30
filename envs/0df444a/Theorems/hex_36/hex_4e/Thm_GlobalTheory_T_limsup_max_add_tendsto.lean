-- Prove2me | Theorems.hex_36.hex_4e.Thm_GlobalTheory_T_limsup_max_add_tendsto
-- name    : GlobalTheory.T.limsup_max_add_tendsto
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:29:40.158608+00:00
-- url     : https://prove2.me/theorems/364eb54c-8379-4e50-b547-d82c4f20fbcb
-- title:
--   T: limsup max add tendsto
-- statement:
--   The T construction uses the limsup max add tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LimsupMaxAddTendstoStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LimsupMaxAddTendstoStatement.lean#L11-L12

import Mathlib
import Definitions.hex_13.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimsupMaxAddTendsto
import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_23.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimsupMaxAddTendstoStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.limsup_max_add_tendsto : ∀ (α : Type) (l : Filter α) [l.NeBot] (c f : α → ℝ) (c₀ κ M : ℝ), Filter.Tendsto c l (nhds c₀) → (∀ᶠ t in l, f t ≤ M) → Filter.limsup (fun t => max (c t + f t) (-κ)) l = (max ((c₀ : EReal) + Filter.limsup (fun t => (f t : EReal)) l) ((-κ : ℝ) : EReal)).toReal := by sorry
