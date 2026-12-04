-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PDTrunc.sq_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:07:11.466198+00:00
-- url     : https://prove2.me/submissions/c4de3958-6c15-4bf2-a189-21b7e32d5948

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_ee.hex_ed.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_FilIsSubDPIdeal
import Definitions.hex_64.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FilteredCohomologyRestrictionBijective
import Theorems.hex_94.hex_cb.Thm_GlobalTheory_LogCris_Thick_pdPow_zero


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
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PDTrunc
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {γ : DividedPowers I} {X : Scheme.{0}}
  {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I} {Q Q' : ObjectProperty (Thick (nlFun γ 0 X q κ))}
namespace GlobalTheory.CompanionTheory.PDTrunc
theorem _root_.solution (Q : ObjectProperty (Thick (nlFun γ 0 X q κ))) (r r' : ℤ) (hr : r' ≤ 0) (T : Q.FullSubcategory) :
    Subsingleton ((sq (sFil Q r) (sFil Q r')).obj T) := by
  have e : (sFil Q r').S T = ⊤ := by
    have : r'.toNat = 0 := Int.toNat_of_nonpos hr
    change T.obj.pdPow r'.toNat = ⊤
    rw [this, Thick.pdPow_zero]
  have : Subsingleton ((sP Q).A.obj T ⧸ (sFil Q r').S T) := Ideal.Quotient.subsingleton_iff.2 e
  exact ⟨fun a b => Subtype.ext (Subsingleton.elim (α := (sP Q).A.obj T ⧸ (sFil Q r').S T) a.1 b.1)⟩
end GlobalTheory.CompanionTheory.PDTrunc
