-- Prove2me | solution 1 for GlobalTheory.hilbert_schur
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:26:49.92073+00:00
-- url     : https://prove2.me/submissions/158a45b4-5dee-49ef-baa5-bd33d05da4ad

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_4b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HilbertSchurUnitaryIrreducibleScalar
import Theorems.hex_b4.hex_e0.Thm_GlobalTheory_hilbert_schur_selfAdjoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S Matrix MeasureTheory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (G : Type) [Group G] (π : G →* (H →L[ℂ] H)), (∀ g v, ‖π g v‖ = ‖v‖) → (∀ S : Submodule ℂ H, IsClosed (S : Set H) → (∀ g, ∀ v ∈ S, π g v ∈ S) → S = ⊥ ∨ S = ⊤) → ∀ A : H →L[ℂ] H, (∀ g, π g * A = A * π g) → ∃ c : ℂ, A = c • (1 : H →L[ℂ] H) := by
  intro H _ _ _ G _ π hn hirr A hc
  have hstar : ∀ g, star (π g) = π g⁻¹ := by
    intro g
    have h1 : star (π g) * π g = 1 :=
      (ContinuousLinearMap.norm_map_iff_adjoint_comp_self (π g)).1 (hn g)
    calc star (π g) = star (π g) * (π g * π g⁻¹) := by
          rw [← map_mul, mul_inv_cancel, map_one, mul_one]
      _ = π g⁻¹ := by rw [← mul_assoc, h1, one_mul]
  have hc' : ∀ g, π g * star A = star A * π g := by
    intro g
    have := congrArg star (hc g⁻¹)
    rw [star_mul, star_mul, hstar, inv_inv] at this
    exact this.symm
  obtain ⟨b, hb⟩ := hilbert_schur_selfAdjoint H G π hirr (A + star A)
    (IsSelfAdjoint.add_star_self A) (fun g => by rw [mul_add, add_mul, hc, hc'])
  obtain ⟨c, hc2⟩ := hilbert_schur_selfAdjoint H G π hirr (Complex.I • (A - star A))
    (by
      rw [IsSelfAdjoint, star_smul, star_sub, star_star, Complex.star_def, Complex.conj_I,
        neg_smul, ← smul_neg, neg_sub])
    (fun g => by rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, hc, hc'])
  refine ⟨(1 / 2 : ℂ) * (b - Complex.I * c), ?_⟩
  have h3 : A - star A = (-(Complex.I * c)) • (1 : H →L[ℂ] H) := by
    rw [neg_smul, mul_smul, ← hc2, smul_smul, Complex.I_mul_I, neg_smul, neg_neg, one_smul]
  rw [mul_smul, sub_eq_add_neg, add_smul, ← hb, ← h3]
  module
end GlobalTheory
