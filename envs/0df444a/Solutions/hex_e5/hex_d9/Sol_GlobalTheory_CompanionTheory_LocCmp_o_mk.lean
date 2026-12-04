-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocCmp.o_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:04:59.910241+00:00
-- url     : https://prove2.me/submissions/b81ba54e-df6f-4791-bc0d-c3fb387562df

import Mathlib
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_ed.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMapStatement
import Definitions.hex_c3.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHBijOfRes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocCmp
variable {R : Type} [CommRing R] {C C' : Type 1} [Category.{0} C] [Category.{0} C']
  {Φ : PDF R C} {Φ' : PDF R C'} {c : IdF Φ'.A}
namespace GlobalTheory.CompanionTheory.LocCmp
theorem _root_.solution (m : QMor Φ Φ' c) (B : IdF Φ'.A) (hB : ∀ T, c.S T ≤ B.S T) (T : C') (x : Φ.A.obj (m.G.obj T)) (y : Φ'.A.obj T)
    (h : m.ρ T x = Ideal.Quotient.mk _ y) :
    ((m.o B hB).τ T x : sqM (IdF.top Φ'.A) B T).1 = Ideal.Quotient.mk _ y := by
  change Ideal.Quotient.factor (hB T) (m.ρ T x) = _
  rw [h]
  rfl
end GlobalTheory.CompanionTheory.LocCmp
