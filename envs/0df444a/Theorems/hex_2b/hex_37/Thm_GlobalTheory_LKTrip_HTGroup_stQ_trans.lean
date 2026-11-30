-- Prove2me | Theorems.hex_2b.hex_37.Thm_GlobalTheory_LKTrip_HTGroup_stQ_trans
-- name    : GlobalTheory.LKTrip.HTGroup.stQ_trans
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:06:34.171422+00:00
-- url     : https://prove2.me/theorems/2b37e6c8-6709-4eca-98f5-614f6dd8e223
-- title:
--   HTGroup: st Q trans
-- statement:
--   The HTGroup construction uses the st Q trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsCyclotomicExtensionQI.lean#L572-L575
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsCyclotomicExtensionQI.lean#L572-L575

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain
open scoped TensorProduct RestrictedProduct
open GlobalTheory GlobalTheory.LKTrip
attribute [instance] HTGroup.fieldF HTGroup.numF HTGroup.cmF HTGroup.ringC HTGroup.algC HTGroup.algQC
  HTGroup.towerC HTGroup.finC HTGroup.centralC HTGroup.simpleC
open GlobalTheory.LKTrip.HTGroup
variable {p : ℕ} [Fact p.Prime] (G : HTGroup p)

theorem GlobalTheory.LKTrip.HTGroup.stQ_trans {γ γ' γ'' : G.GQ} (h : G.StQ γ γ') (h' : G.StQ γ' γ'') : G.StQ γ γ'' := by sorry
