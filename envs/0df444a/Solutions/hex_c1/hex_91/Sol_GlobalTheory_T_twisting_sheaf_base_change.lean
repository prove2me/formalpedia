-- Prove2me | solution 1 for GlobalTheory.T.twisting_sheaf_base_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:44:39.616161+00:00
-- url     : https://prove2.me/submissions/063e0b54-0de8-4473-bc43-2880124c0a84

import Mathlib
import Definitions.hex_a6.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistingSheafBaseChange
import Mathlib
import Definitions.hex_2e.hex_6b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_IsTautologicalLineAt
import Definitions.hex_9b.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistingSheafBaseChangeStatement
import Theorems.hex_82.hex_d8.Thm_GlobalTheory_CompanionTheory_ConeTwistingSheaf_isTwistingSheaf_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') {X : Scheme.{0}} (p : X ⟶ Sp R) (D : E.LineData X), IsTautologicalLine p D → IsTautologicalLine (pullback.snd p (spMap φ)) (D.pb (pullback.fst p (spMap φ))) := by
  first | exact @GlobalTheory.CompanionTheory.ConeTwistingSheaf.isTwistingSheaf_pullback | exact GlobalTheory.CompanionTheory.ConeTwistingSheaf.isTwistingSheaf_pullback | (intros; apply GlobalTheory.CompanionTheory.ConeTwistingSheaf.isTwistingSheaf_pullback <;> assumption)
end _root_.GlobalTheory.T
