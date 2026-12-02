-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CrisLog.isLog_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T12:08:35.272468+00:00
-- url     : https://prove2.me/submissions/cf608ca5-2e82-4dcc-8522-e7b472f80795

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_14.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLogUnique
import Theorems.hex_20.hex_1c.Thm_GlobalTheory_CompanionTheory_CrisLog_dpw_mem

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
theorem _root_.solution (A : PAlg l) (n : ℕ) (w : A.W) (hw : A.th w = 1) : ∃ y, IsLog A n w y := by
  have h0 : A.th (w - 1) = 0 := by rw [map_sub, hw, map_one, sub_self]
  exact ⟨_, fun k => ⟨dpw k (w - 1), dpw_mem A h0 k⟩, fun _ => rfl, rfl⟩
end GlobalTheory.CompanionTheory.CrisLog
