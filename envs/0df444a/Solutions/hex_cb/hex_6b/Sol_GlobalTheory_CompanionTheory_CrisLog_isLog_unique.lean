-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CrisLog.isLog_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T12:05:28.340139+00:00
-- url     : https://prove2.me/submissions/18182fd2-f431-439c-8f27-4a50e1318078

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_14.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLogUnique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CrisLog
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.CrisLog
theorem _root_.solution (A : PAlg l) (n : ℕ) (w : A.W) (y y' : A.Acr n) (h : IsLog A n w y)
    (h' : IsLog A n w y') : y = y' := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨g', hg', rfl⟩ := h'
  have e : g = g' := funext fun k => Subtype.ext ((hg k).trans (hg' k).symm)
  rw [e]
end GlobalTheory.CompanionTheory.CrisLog
