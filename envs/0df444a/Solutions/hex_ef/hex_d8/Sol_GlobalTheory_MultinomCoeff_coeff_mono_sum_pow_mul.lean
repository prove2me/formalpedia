-- Prove2me | solution 1 for GlobalTheory.MultinomCoeff.coeff_mono_sum_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:50:51.400928+00:00
-- url     : https://prove2.me/submissions/763eae81-0695-4b30-88d4-29017c2567b0

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_69.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSumPowMulFactorial
import Theorems.hex_3a.hex_a7.Thm_GlobalTheory_MultinomCoeff_coeff_mono_X_mul
import Theorems.hex_aa.hex_64.Thm_GlobalTheory_MultinomCoeff_sum_powersetCard_insert

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm GlobalTheory.FlagCurve Formalism.DegreeFormula
open GlobalTheory GlobalTheory.MultinomCoeff
namespace GlobalTheory.MultinomCoeff
theorem _root_.solution {σ : Type} [DecidableEq σ] (C R : Finset σ) (k : ℕ) (ω : MvPolynomial σ ℝ) :
    coeff (mono R) ((∑ s ∈ C, X s) ^ k * ω)
      = (k.factorial : ℝ) * ∑ U ∈ (R ∩ C).powersetCard k, coeff (mono (R \ U)) ω := by
  induction k generalizing ω with
  | zero => simp
  | succ k ih =>
    have hin : ∀ U ∈ (R ∩ C).powersetCard k,
        coeff (mono (R \ U)) ((∑ s ∈ C, X s) * ω)
          = ∑ s ∈ (R ∩ C) \ U, coeff (mono (R \ insert s U)) ω := by
      intro U _
      rw [Finset.sum_mul, coeff_sum]
      simp_rw [coeff_mono_X_mul]
      rw [Finset.sum_ite_mem]
      have : C ∩ (R \ U) = (R ∩ C) \ U := by
        ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
      rw [this]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sdiff_insert]
    rw [pow_succ, mul_assoc, ih, Finset.sum_congr rfl hin,
      sum_powersetCard_insert (R ∩ C) k (fun V => coeff (mono (R \ V)) ω), Nat.factorial_succ]
    push_cast; ring
end GlobalTheory.MultinomCoeff
