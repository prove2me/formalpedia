-- Prove2me | solution 2 for CrystallineSemistableComparison.HT.pdOm_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T17:47:40.584182+00:00
-- url     : https://prove2.me/submissions/f2487b49-2159-4f2d-8d70-337e3af6eefd

import Mathlib
import Definitions.hex_d9.hex_18.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernClassInFamily
import Definitions.hex_55.hex_30.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_EtDefs
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_a9.hex_1a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsLiftOneSOfLevEqOne
import Theorems.hex_18.hex_36.Thm_CrystallineSemistableComparison_HT_subMor_one
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge Formalism.Per6
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open CH PAlg
variable {b b' : Base} {L : b.Fun} {L' : b'.Fun} {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] {c : Λ →+* b.R} {c' : Λ' →+* b'.R}
  {σ : b.R →+* b'.R} (m : GlobalTheory.LogCris.Mor L L' σ) (σ₀ : Λ →+* Λ') (hσ : ∀ a, σ (c a) = c' (σ₀ a))
namespace CrystallineSemistableComparison.HT
theorem _root_.solution : (pdOm m σ₀ hσ 0).pull 0 (pdOne L c) = pdOne L' c' :=
  subMor_one (A := B.OA L c) (A' := B.OA L' c') (B.omMor m σ₀ hσ) (fun _ => rfl) rfl rfl _ _ _
end CrystallineSemistableComparison.HT
