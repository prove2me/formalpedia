-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FixInj.idemSum_mul_teichmuller
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:52:25.868459+00:00
-- url     : https://prove2.me/submissions/35ab6d1f-e5a5-4051-8ea8-58b71e7b7b9a

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_2a.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentSumInjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FixInj
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.FixInj
theorem _root_.solution (A : PAlg l) (n : ℕ) [NeZero (l ^ n)] (e : ZMod (l ^ n) → A.A)
    (he : CompleteOrthogonalIdempotents e) (a : ZMod (l ^ n)) (z : A.A) :
    A.idemSum n e * Ideal.Quotient.mk (Ideal.span {(l : A.W) ^ n})
        (WittVector.teichmuller l (e a * z)) =
      (a.val : A.Wn n) * Ideal.Quotient.mk (Ideal.span {(l : A.W) ^ n})
        (WittVector.teichmuller l (e a * z)) := by
  have hterm : ∀ c : ZMod (l ^ n),
      Ideal.Quotient.mk (Ideal.span {(l : A.W) ^ n}) (WittVector.teichmuller l (e c)) *
        Ideal.Quotient.mk (Ideal.span {(l : A.W) ^ n}) (WittVector.teichmuller l (e a * z)) =
      Ideal.Quotient.mk (Ideal.span {(l : A.W) ^ n})
        (WittVector.teichmuller l (e c * (e a * z))) := by
    intro c
    rw [← map_mul, ← map_mul]
  unfold PAlg.idemSum
  rw [Finset.sum_mul, Finset.sum_eq_single a]
  · rw [mul_assoc, hterm, ← mul_assoc, he.idem a]
  · intro c _ hc
    rw [mul_assoc, hterm, ← mul_assoc, he.ortho hc, zero_mul, WittVector.teichmuller_zero, map_zero,
      mul_zero]
  · intro h
    exact absurd (Finset.mem_univ a) h
end GlobalTheory.CompanionTheory.FixInj
