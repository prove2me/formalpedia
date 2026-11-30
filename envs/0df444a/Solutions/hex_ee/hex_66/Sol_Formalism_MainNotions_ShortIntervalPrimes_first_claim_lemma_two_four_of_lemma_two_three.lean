-- Prove2me | solution 1 for Formalism.MainNotions.ShortIntervalPrimes.first_claim_lemma_two_four_of_lemma_two_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:34:06.286897+00:00
-- url     : https://prove2.me/submissions/782293b6-f4aa-4670-aafa-52d8960f7a2c

import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_44.hex_be.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmoothedRemainderRealIntegralFormula
import Definitions.hex_bb.hex_91.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ExpNegLeDivPowFour
import Definitions.hex_0a.hex_c9.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_PrimesInProgressionCountLowerBound
import Definitions.hex_a4.hex_5c.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmallPrimeFactorSumBound
import Definitions.hex_ae.hex_d4.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmoothedRemainderRealHasDerivBound
import Definitions.hex_7d.hex_bf.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_PsiZeroIntegral
import Definitions.hex_d5.hex_dc.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_HasDerivAtLogSquareAntiderivative
import Definitions.hex_08.hex_b4.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ShortIntervalImpliesProgressionsStatement
import Definitions.hex_6a.hex_61.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_CharacterEstimateOfHypothesis
import Definitions.hex_83.hex_fc.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LipschitzWeightAndMinimum
import Definitions.hex_52.hex_df.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PrimeCongruenceConditions
import Definitions.hex_cc.hex_9d.Def_Formalism_ZetaNonvanishing_GzLipschitz
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_d0.hex_5f.Def_Formalism_SharpRestriction_GlobalSchurBounds_FirstClaimLemmaTwoFourOfLemmaTwoThree
import Theorems.hex_61.hex_0c.Thm_Formalism_MainNotions_ShortIntervalPrimes_primes_in_progressions_short_intervals
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_d9.hex_92.Thm_Formalism_HermitianLattices_GL2PrimeSums_primesInProgressionCountLowerBound
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_55.hex_01.Thm_Formalism_landauIteratedDerivatives_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ShortIntervalPrimes
open Finset Filter Topology ArithmeticFunction MeasureTheory Formalism.MainNotions.GlobalTheoryTheory
open Br
namespace Formalism.MainNotions.ShortIntervalPrimes
theorem _root_.solution {cQ C0 Cr cr c1 c2 : ℝ} (hC0 : 0 < C0) (hCr : 0 < Cr) (hcr : 0 < cr) (hc2 : 0 < c2)
    (h : ShortIntervalLowerBound ℚ cQ C0 Cr cr c1 c2) (hd : RatDict) (eps : ℝ) (he0 : 0 < eps) (he1 : eps < 1) :
    ∃ x0 : ℝ, 1 < x0 ∧ ∀ x : ℝ, x0 ≤ x → Conclusion4a x eps := by
  obtain ⟨x₀, hx₀⟩ := Formalism.HermitianLattices.GL2PrimeSums.primesInProgressionCountLowerBound C0 Cr cr c2 hC0 hCr hcr hc2 (primes_in_progressions_short_intervals h hd) eps he0 he1
  refine ⟨max x₀ 2, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro x hx m0 hm0 h8 _ a0 hcop _ X hX h1 h2
  have hm3 : 3 ≤ m0 := by
    have := Nat.le_of_dvd hm0 h8
    omega
  have hm0z : (0 : ℤ) < (m0 : ℤ) := by exact_mod_cast hm0
  set a₀ : ℕ := (a0 % (m0 : ℤ)).toNat with ha₀
  have ha₀z : (a₀ : ℤ) = a0 % (m0 : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hm0z.ne')
  have hcop' : Nat.Coprime a₀ m0 := by
    rw [← Nat.isCoprime_iff_coprime, ha₀z]
    have e : a0 % (m0 : ℤ) = a0 + (m0 : ℤ) * (-(a0 / (m0 : ℤ))) := by
      have := Int.emod_add_mul_ediv a0 (m0 : ℤ)
      linarith
    rw [e]
    exact (IsCoprime.add_mul_left_left_iff).2 hcop
  have key := hx₀ x ((le_max_left _ _).trans hx) m0 a₀ hm3 hcop' X hX h1 h2
  refine key.trans ?_
  have hsub : Formalism.HermitianLattices.GL2PrimeSums.PP m0 a₀ X ⊆ PPset m0 a0 X := by
    intro q hq
    unfold Formalism.HermitianLattices.GL2PrimeSums.PP at hq
    unfold PPset
    rw [Finset.mem_filter, Finset.mem_Ioc] at hq
    rw [Finset.mem_filter, Finset.mem_Icc]
    obtain ⟨⟨hq1, hq2⟩, hqp, hqa⟩ := hq
    refine ⟨⟨hqp.one_lt.le, hq2⟩, hqp, ?_, Nat.lt_of_floor_lt hq1⟩
    have h3 : (q : ℤ) ≡ (a₀ : ℤ) [ZMOD (m0 : ℤ)] := (Int.natCast_modEq_iff).2 hqa
    rw [ha₀z] at h3
    exact h3.trans (Int.mod_modEq a0 _)
  exact_mod_cast Finset.card_le_card hsub
end Formalism.MainNotions.ShortIntervalPrimes
