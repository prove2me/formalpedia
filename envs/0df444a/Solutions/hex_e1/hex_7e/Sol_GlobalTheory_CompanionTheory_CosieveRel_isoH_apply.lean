-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CosieveRel.isoH_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:00:55.11187+00:00
-- url     : https://prove2.me/submissions/d4572e5e-671e-4433-8cfc-a03e04cfb90a

import Mathlib
import Definitions.hex_d4.hex_86.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SEqOne
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_61.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatBaseChangeCohomology
import Definitions.hex_50.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatBaseChangeCohomologyFamily

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CosieveRel
universe w w'
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C]
namespace GlobalTheory.CompanionTheory.CosieveRel
theorem _root_.solution (F : C ⥤ ModuleCat.{0} R) {U P : ObjectProperty C} (h : P ≤ U) (j : ℕ) (x : HU F P j) :
    isoH F h j x = (dirMor F U P).pull j x := rfl
end GlobalTheory.CompanionTheory.CosieveRel
