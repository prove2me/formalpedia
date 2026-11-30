-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FixInj.idem_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:04:25.123935+00:00
-- url     : https://prove2.me/submissions/9b8b4e36-256b-4cbd-b859-4b0e407436ee

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_2a.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentSumInjective
import Theorems.hex_0b.hex_e6.Thm_GlobalTheory_CompanionTheory_FixInj_mul_eq_zero_of_ne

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
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] (A : PAlg l) (n : ℕ) (e e' : ZMod (l ^ n) → A.A), (haveI : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩; CompleteOrthogonalIdempotents e ∧ CompleteOrthogonalIdempotents e') → A.idemSum n e = A.idemSum n e' → e = e' := by
  intro l _ A n e e' h hs
  haveI : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  obtain ⟨he, he'⟩ : CompleteOrthogonalIdempotents e ∧ CompleteOrthogonalIdempotents e' := h
  funext a
  have h1 : e a = e a * e' a := by
    calc e a = e a * ∑ b, e' b := by rw [he'.complete, mul_one]
      _ = ∑ b, e a * e' b := Finset.mul_sum _ _ _
      _ = e a * e' a := Finset.sum_eq_single a
          (fun b _ hb => mul_eq_zero_of_ne A n e e' he he' hs (Ne.symm hb))
          (fun h => absurd (Finset.mem_univ a) h)
  have h2 : e' a = e a * e' a := by
    calc e' a = (∑ b, e b) * e' a := by rw [he.complete, one_mul]
      _ = ∑ b, e b * e' a := Finset.sum_mul _ _ _
      _ = e a * e' a := Finset.sum_eq_single a
          (fun b _ hb => mul_eq_zero_of_ne A n e e' he he' hs hb)
          (fun h => absurd (Finset.mem_univ a) h)
  exact h1.trans h2.symm
end GlobalTheory.CompanionTheory.FixInj
