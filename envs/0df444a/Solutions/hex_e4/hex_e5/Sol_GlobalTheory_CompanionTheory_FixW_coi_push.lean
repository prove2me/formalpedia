-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FixW.coi_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:53:36.089874+00:00
-- url     : https://prove2.me/submissions/861060dc-00ff-4b20-b059-f1d56b4c31b0

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_dc.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrthogonalIdempotentsOfPowPrimeEqSelf
import Definitions.hex_88.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemFixedIffIdempotentSum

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
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FixW
variable {R I J : Type} [CommRing R] [Fintype I] [Fintype J]
namespace GlobalTheory.CompanionTheory.FixW
theorem _root_.solution [DecidableEq J] {e : I → R} (he : CompleteOrthogonalIdempotents e) (v : I → J) :
    CompleteOrthogonalIdempotents fun c => ∑ i with v i = c, e i := by
  refine ⟨⟨fun c => he.1.isIdempotentElem_sum, fun c c' h => ?_⟩, ?_⟩
  · change (∑ i with v i = c, e i) * (∑ i with v i = c', e i) = 0
    rw [Finset.sum_mul_sum]
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => he.ortho ?_
    rintro rfl
    exact h ((Finset.mem_filter.1 hi).2.symm.trans (Finset.mem_filter.1 hj).2)
  · rw [Finset.sum_fiberwise]
    exact he.complete
end GlobalTheory.CompanionTheory.FixW
