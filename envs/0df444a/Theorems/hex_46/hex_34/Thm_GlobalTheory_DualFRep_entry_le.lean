-- Prove2me | Theorems.hex_46.hex_34.Thm_GlobalTheory_DualFRep_entry_le
-- name    : GlobalTheory.DualFRep.entry_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:28:48.077753+00:00
-- url     : https://prove2.me/theorems/4634e828-a905-5026-acf9-7825825ef4d7
-- title:
--   Dual FRep: entry le
-- statement:
--   The Dual FRep construction uses the entry le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsFRepDualStandardUnitaryRep.lean#L31-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsFRepDualStandardUnitaryRep.lean#L31-L40

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_79.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFRepDualStandardUnitaryRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory
open GlobalTheory.DualFRep
variable {n : ℕ}

theorem GlobalTheory.DualFRep.entry_le {k r : ℕ} (g : Mx k r) (a b : Fin (2 * r + k + 1)) : ‖g a b‖ ≤ B.gN g := by sorry
