-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LogEpsP.cris_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:07:16.727847+00:00
-- url     : https://prove2.me/submissions/b8fcadd4-14a5-4ad1-a404-85fdeebf8ee4

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_c5.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AcrisZeroImageDividedPower
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_CompanionTheory_LogEpsP_cris_eq_zero
import Theorems.hex_1b.hex_c3.Thm_GroundTheory_PAdicHodge_ACris_isAdicSum_log


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LogEpsP
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.LogEpsP
theorem _root_.solution (A : PAlg l) (n : ℕ) {x : Ainf l} (hx : x ∈ RingHom.ker (theta0 l)) :
    A.cris n (ACris.log hx) = ∑ k ∈ Finset.range (l * n), A.cris n (ACris.logTerm hx k) := by
  obtain ⟨N, hN⟩ := ACris.isAdicSum_log hx n
  have h2 := cris_eq_zero A n (hN (max N (l * n)) (le_max_left _ _))
  rw [map_sub, sub_eq_zero, map_sum,
    ← Finset.sum_range_add_sum_Ico _ (le_max_right N (l * n)),
    Finset.sum_eq_zero (s := Finset.Ico (l * n) (max N (l * n))) (fun k hk =>
      cris_eq_zero A n (ACris.logTerm_mem hx (Finset.mem_Ico.1 hk).1)), add_zero] at h2
  exact h2
end GlobalTheory.CompanionTheory.LogEpsP
