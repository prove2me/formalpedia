-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeZcls.inv_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:41:38.441627+00:00
-- url     : https://prove2.me/submissions/6c2b04a0-a7b4-4a95-a41a-985683b1f980

import Mathlib
import Definitions.hex_34.hex_12.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_Precomp
import Definitions.hex_6e.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedLogMultiplicative
import Definitions.hex_b3.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeLiftRatioMemIdeal
import Definitions.hex_6e.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClassIndependent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeZcls
variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}
namespace GlobalTheory.CompanionTheory.ConeZcls
theorem _root_.solution (T : Thick (smFun X q)) (a : T.Bˣ) (ha : (a : T.B) - 1 ∈ T.J) :
    ((a⁻¹ : T.Bˣ) : T.B) - 1 ∈ T.J := by
  have : ((a⁻¹ : T.Bˣ) : T.B) - 1 = -(((a⁻¹ : T.Bˣ) : T.B) * ((a : T.B) - 1)) := by
    rw [mul_sub, Units.inv_mul]; ring
  rw [this]
  exact T.J.neg_mem (T.J.mul_mem_left _ ha)
end GlobalTheory.CompanionTheory.ConeZcls
