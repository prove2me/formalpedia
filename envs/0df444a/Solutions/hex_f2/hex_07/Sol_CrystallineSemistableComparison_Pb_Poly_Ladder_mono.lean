-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Poly.Ladder.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T19:05:09.655932+00:00
-- url     : https://prove2.me/submissions/2ce37e36-2868-42c2-857e-9780d0f91da3

import Mathlib
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_ed.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMapStatement
import Definitions.hex_5b.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CohomologyVanishingShortExactStatement
import Definitions.hex_48.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CohomologyVanishingOfTrivialFrameStatement
import Definitions.hex_0e.hex_51.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_VanishingOfLadder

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
noncomputable section
open CategoryTheory
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
namespace CrystallineSemistableComparison.Pb
namespace Poly.Ladder
theorem _root_.solution {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C} {Q : Poly Φ}
    {a b : ℤ → IdF Φ.A} {r r' : ℤ} (h : Q.Ladder a b r) (hr : r' ≤ r) : Q.Ladder a b r' :=
  ⟨h.le, fun r'' h' => h.ca r'' (h'.trans hr), fun r'' h' => h.cb r'' (h'.trans hr)⟩
end Poly.Ladder
end CrystallineSemistableComparison.Pb
