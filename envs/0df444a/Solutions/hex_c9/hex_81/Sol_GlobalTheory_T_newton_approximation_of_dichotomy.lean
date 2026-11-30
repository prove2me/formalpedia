-- Prove2me | solution 1 for GlobalTheory.T.newton_approximation_of_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:10:20.145495+00:00
-- url     : https://prove2.me/submissions/0f6f486f-f2ee-4308-bed2-3b5d32d07e93

import Mathlib
import Definitions.hex_1c.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewtonApproximationOfDichotomy
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_51.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewtonApproximationOfDichotomyStatement
import Theorems.hex_6f.hex_20.Thm_GlobalTheory_CompanionTheory_NewtonStep_step_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {S : Type} [CommRing S] (ϖ : S), ϖ ∈ (⊥ : Ideal S).jacobson → ϖ ∈ nonZeroDivisors S → Dich ϖ → Aic (S ⧸ Ideal.span {ϖ ^ 2}) → Step ϖ := by
  first | exact @GlobalTheory.CompanionTheory.NewtonStep.step_comp | exact GlobalTheory.CompanionTheory.NewtonStep.step_comp | (intros; apply GlobalTheory.CompanionTheory.NewtonStep.step_comp <;> assumption)
end _root_.GlobalTheory.T
