-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocCmp.tr_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:07:56.753625+00:00
-- url     : https://prove2.me/submissions/981ba2f8-1698-4431-ae9f-5590772c0d1b

import Mathlib
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_ed.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMapStatement
import Definitions.hex_c3.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHBijOfRes
import Theorems.hex_12.hex_7e.Thm_GlobalTheory_CompanionTheory_LocCmp_tr_pull
import Theorems.hex_17.hex_16.Thm_CrystallineSemistableComparison_P_adj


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
variable {R : Type} [CommRing R] {D D' P P' : Type 1} [Category.{0} D] [Category.{0} D'] [Category.{0} P] [Category.{0} P']
  {F : D ⥤ ModuleCat.{0} R} {F' : D' ⥤ ModuleCat.{0} R}
namespace GlobalTheory.CompanionTheory.LocCmp
theorem _root_.solution (m₀ : CH.Mor F F' (RingHom.id R)) {L : P ⥤ D} {L' : P' ⥤ D'} (K : P' ⥤ P) (η : K ⋙ L ⟶ L' ⋙ m₀.G)
    {U : D ⥤ P} {U' : D' ⥤ P'} (a : L ⊣ U) (a' : L' ⊣ U') (n : ℕ) :
    Function.Bijective (m₀.pull n) ↔ Function.Bijective ((tr m₀ L L' K η).pull n) := by
  have h := CrystallineSemistableComparison.P.adj F L U a n
  have h' := CrystallineSemistableComparison.P.adj F' L' U' a' n
  have e : ((tr m₀ L L' K η).pull n : _ → _) ∘ (CH.Mor.restrict F L).pull n =
      (CH.Mor.restrict F' L').pull n ∘ m₀.pull n := funext fun x => tr_pull m₀ L L' K η n x
  rw [← Function.Bijective.of_comp_iff _ h, e, Function.Bijective.of_comp_iff' h']
end GlobalTheory.CompanionTheory.LocCmp
