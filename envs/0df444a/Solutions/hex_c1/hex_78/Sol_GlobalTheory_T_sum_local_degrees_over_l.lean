-- Prove2me | solution 1 for GlobalTheory.T.sum_local_degrees_over_l
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:11:25.700832+00:00
-- url     : https://prove2.me/submissions/ebf85352-6e5c-4af7-b190-44e804b60358

import Mathlib
import Definitions.hex_9a.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumLocalDegreesOverL
import Definitions.hex_d5.hex_43.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PairSums_SumPair
import Definitions.hex_59.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumLocalDegreesOverLStatement
import Theorems.hex_03.hex_6d.Thm_GlobalTheory_CompanionTheory_GreenbergWiles_sum_locDeg_eq_finrank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Representation Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.Published GlobalTheory.Published.PoitouTate PositivityTheory.S2pt
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (l : ℕ) [Fact l.Prime] (T : Finset (HeightOneSpectrum (𝓞 F))), (∀ v, v ∈ T ↔ ((l : ℕ) : 𝓞 F) ∈ v.asIdeal) → ∑ v ∈ T, locDeg v = Module.finrank ℚ F := by
  first | exact @GlobalTheory.CompanionTheory.GreenbergWiles.sum_locDeg_eq_finrank | exact GlobalTheory.CompanionTheory.GreenbergWiles.sum_locDeg_eq_finrank | (intros; apply GlobalTheory.CompanionTheory.GreenbergWiles.sum_locDeg_eq_finrank <;> assumption)
end _root_.GlobalTheory.T
