-- Prove2me | Theorems.hex_44.hex_38.Thm_GlobalTheory_PMon_Ram_jumpSum_mono_of_le
-- name    : GlobalTheory.PMon.Ram.jumpSum_mono_of_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:48:25.645534+00:00
-- url     : https://prove2.me/theorems/443810dd-80bf-5da2-b381-979c93d3586a
-- title:
--   Ram: jump Sum mono of le
-- statement:
--   The Ram construction uses the jump Sum mono of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RamificationJumpSumMonoOfLe.lean#L8-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RamificationJumpSumMonoOfLe.lean#L8-L31

import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_1a.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RamificationJumpSumMonoOfLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Ram
open Classical

theorem GlobalTheory.PMon.Ram.jumpSum_mono_of_le :
    ∀ (G : Type) [Group G] (R : ℕ → Subgroup G) (A B C : Subgroup G), Antitone R → (∃ m, R m = ⊥) →
      (∀ t, A ⊓ R t ≤ C → A ⊓ R t ≤ B) → jumpSum R A B ≤ jumpSum R A C := by sorry
