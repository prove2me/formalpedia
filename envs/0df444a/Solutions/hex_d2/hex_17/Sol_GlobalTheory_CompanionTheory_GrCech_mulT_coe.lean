-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GrCech.mulT_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:32:22.31724+00:00
-- url     : https://prove2.me/submissions/7ad0636a-98e6-48d3-8cfe-60c44c2250d6

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_24.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsStrictlySemistable
import Definitions.hex_4b.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubMemOfMk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GrCech
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C} {Fil : ℤ → IdF Φ.A}
namespace GlobalTheory.CompanionTheory.GrCech
theorem _root_.solution (r : ℤ) {T : C} (u : Φ.A.obj T) (x : (gr Fil r).obj T) :
    (show sqM (Fil r) (Fil (r + 1)) T from mulT Fil r u x).1 =
      Ideal.Quotient.mk _ u * (show sqM (Fil r) (Fil (r + 1)) T from x).1 := rfl
end GlobalTheory.CompanionTheory.GrCech
