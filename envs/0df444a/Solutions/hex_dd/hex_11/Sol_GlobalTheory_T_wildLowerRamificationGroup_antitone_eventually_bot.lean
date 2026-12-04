-- Prove2me | solution 1 for GlobalTheory.T.wildLowerRamificationGroup_antitone_eventually_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:03:38.247962+00:00
-- url     : https://prove2.me/submissions/54125121-1a24-477d-83a9-8e931945cf1f

import Mathlib
import Definitions.hex_26.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WildLowerRamificationGroupAntitoneEventuallyBot
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_1f.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WildLowerRamificationGroupAntitoneEventuallyBotStatement
import Theorems.hex_9d.hex_87.Thm_GlobalTheory_PMon_Ram_wild_antitone_and_eventually_bot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsGalois K L], Antitone (wild K L) ∧ ∃ m, wild K L m = ⊥ := by
  first | exact @GlobalTheory.PMon.Ram.wild_antitone_and_eventually_bot | exact GlobalTheory.PMon.Ram.wild_antitone_and_eventually_bot | (intros; apply GlobalTheory.PMon.Ram.wild_antitone_and_eventually_bot <;> assumption)
end _root_.GlobalTheory.T
