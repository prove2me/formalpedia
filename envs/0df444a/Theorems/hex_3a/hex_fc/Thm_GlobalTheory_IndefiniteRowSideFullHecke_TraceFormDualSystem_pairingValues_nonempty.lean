-- Prove2me | Theorems.hex_3a.hex_fc.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TraceFormDualSystem_pairingValues_nonempty
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem.pairingValues_nonempty
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:37:17.8908+00:00
-- url     : https://prove2.me/theorems/3afcfc32-8f8c-567d-8f3f-7962c994aed3
-- title:
--   Trace Form Dual System: pairing Values nonempty
-- statement:
--   The Trace Form Dual System construction uses the pairing Values nonempty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/TraceFormDualSystem.lean#L213-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/TraceFormDualSystem.lean#L213-L217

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem.pairingValues_nonempty (β : balancedForms E Y) : (pairingValues β).Nonempty := by sorry
