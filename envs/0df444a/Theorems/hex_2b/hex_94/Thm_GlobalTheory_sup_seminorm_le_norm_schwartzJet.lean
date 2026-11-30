-- Prove2me | Theorems.hex_2b.hex_94.Thm_GlobalTheory_sup_seminorm_le_norm_schwartzJet
-- name    : GlobalTheory.sup_seminorm_le_norm_schwartzJet
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:42:25.882927+00:00
-- url     : https://prove2.me/theorems/2b943d2f-73d8-471f-a9b7-6f1bbe977052
-- title:
--   Global Theory: sup seminorm le norm schwartz Jet
-- statement:
--   The Global Theory construction uses the sup seminorm le norm schwartz Jet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFamilyPairingIntegralCommute.lean#L54-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFamilyPairingIntegralCommute.lean#L54-L67

import Mathlib
import Definitions.hex_77.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFamilyPairingIntegralCommute
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
noncomputable section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem GlobalTheory.sup_seminorm_le_norm_schwartzJet (K N : ℕ) (f : SchwartzMap V ℂ) :
    (Finset.Iic (K, N)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2) f ≤ ‖schwartzJet K N f‖ := by sorry
