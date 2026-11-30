-- Prove2me | Theorems.hex_06.hex_66.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TraceFormDualSystem_pairing_of_sum
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem.pairing_of_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:41:08.502201+00:00
-- url     : https://prove2.me/theorems/0666d43d-2241-4aff-acfd-be816fd1c06d
-- title:
--   Trace Form Dual System: pairing of sum
-- statement:
--   The Trace Form Dual System construction uses the pairing of sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/TraceFormDualSystem.lean#L148-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/TraceFormDualSystem.lean#L148-L153

import Mathlib
import Definitions.hex_38.hex_df.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_TraceFormDualSystem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem
variable (E : Type) [Field E] [NumberField E] [IsCMField E]
variable (Y : Type) [AddCommGroup Y] [Module (𝓞 E) Y]
variable {E Y}
variable (E Y)
variable {E Y}
variable (E Y)
variable {E Y}
variable [Module.Finite (𝓞 E) Y] [Module.Projective (𝓞 E) Y]

theorem GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem.pairing_of_sum (l : Exponent E Y) (β : balancedForms E Y) {ι : Type} [Fintype ι]
    (x x' : ι → Y) (h : ∀ y y', l.form y y' = ∑ i, y (x i) * bar E (y' (x' i))) :
    pairing l β = (∑ i, β.1 (x i) (x' i)) / 2 := by sorry
