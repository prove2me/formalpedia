-- Prove2me | Theorems.hex_20.hex_75.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TraceFormDualSystem_pairing_eq_dualSystem
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem.pairing_eq_dualSystem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:41:09.348914+00:00
-- url     : https://prove2.me/theorems/20754a5c-8f16-4a2c-a180-7e7a51ede3c9
-- title:
--   Trace Form Dual System: pairing eq dual System
-- statement:
--   The Trace Form Dual System construction uses the pairing eq dual System property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/TraceFormDualSystem.lean#L143-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/TraceFormDualSystem.lean#L143-L146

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem.pairing_eq_dualSystem (D : DualSystem E Y) (l : Exponent E Y) (β : balancedForms E Y) :
    pairing l β = D.pairing l β := by sorry
