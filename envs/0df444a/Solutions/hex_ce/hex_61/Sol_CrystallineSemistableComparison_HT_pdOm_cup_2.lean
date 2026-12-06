-- Prove2me | solution 2 for CrystallineSemistableComparison.HT.pdOm_cup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T17:47:39.157666+00:00
-- url     : https://prove2.me/submissions/81040dcb-eb7f-4031-bad3-af0f48799fa1

import Mathlib
import Definitions.hex_d9.hex_18.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernClassInFamily
import Definitions.hex_55.hex_30.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_EtDefs
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_a9.hex_1a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsLiftOneSOfLevEqOne
import Theorems.hex_d0.hex_dd.Thm_CrystallineSemistableComparison_HT_subMor_cup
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
theorem _root_.solution {r r' s : ℕ} (e : r + r' = s) {p q n : ℕ} (h : p + q = n) (x : H (B.pdS L c r).fn p) (y : H (B.pdS L c r').fn q) :
    (pdOm m σ₀ hσ s).pull n ((pdPair L c e).cup h x y) =
      (pdPair L' c' e).cup h ((pdOm m σ₀ hσ r).pull p x) ((pdOm m σ₀ hσ r').pull q y) :=
  subMor_cup (A := B.OA L c) (A' := B.OA L' c') (B.omMor m σ₀ hσ) (fun _ _ _ => rfl) _ _ _ _ _ h x y
end CrystallineSemistableComparison.HT
