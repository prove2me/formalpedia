-- Prove2me | Theorems.hex_0e.hex_4d.Thm_UpperTheory_Host_exists_host_with_level_prime
-- name    : UpperTheory.Host.exists_host_with_level_prime
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:56:59.564008+00:00
-- url     : https://prove2.me/theorems/0e4d817d-6d5a-5b0b-ad31-84705adbbde7
-- title:
--   Host: exists host with level prime
-- statement:
--   The Host construction uses the exists host with level prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/ExistsHostWithPrimesCyclicTwoPower.lean#L87-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/ExistsHostWithPrimesCyclicTwoPower.lean#L87-L201

import Mathlib
import Definitions.hex_25.hex_fa.Def_Development_AutomorphicArithmetic_MeanSquareBounds_pairEx
import Definitions.hex_ce.hex_51.Def_Development_AutomorphicArithmetic_CharacterBoxes_PairHyp
import Definitions.hex_ad.hex_4e.Def_Development_AutomorphicArithmetic_ShortNorms_typePrimesN
import Definitions.hex_00.hex_15.Def_Development_AutomorphicArithmetic_ShortNorms_levelPrimeN
import Definitions.hex_93.hex_02.Def_Development_AutomorphicArithmetic_ShortNorms_MulLogLeRpowEventually
import Definitions.hex_d9.hex_ad.Def_Development_AutomorphicArithmetic_CoprimeRanks_AdmChi
import Definitions.hex_00.hex_6c.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_ExistsHost
import Definitions.hex_e6.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormPrimesImagQuadShortIntervalLowerBoundStatement
import Definitions.hex_71.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitRanksBasicBoundsLargeScale
import Definitions.hex_b4.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormOneIffOfSqrt
import Definitions.hex_f3.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormOneModEqOneAndOfDvd
import Definitions.hex_de.hex_54.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_ExistsHostWithPrimesCyclicTwoPower
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_3b.hex_29.Thm_QH_pairEx
import Theorems.hex_44.hex_d5.Thm_UpperTheory_T3_levelPrimeN
import Theorems.hex_2d.hex_29.Thm_UpperTheory_T3_typePrimesN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.Host
open Formalism.BasicNotions Formalism.MainNotions Formalism.FrobeniusOrbits GlobalTheory.EX NumberField

theorem UpperTheory.Host.exists_host_with_level_prime (eps c : ℝ) (h0 : 0 < eps) (h1 : eps < 1 / 52) (hc : 1 / 2 ≤ c) :
    ∃ x0 : ℝ, ∀ (s : Scale) (R : Ranks), s.eps = eps → x0 ≤ s.x → RankVal s R → 2 ≤ R.e →
      R.toFrame = Formalism.HC.cyclicFrame R.e →
      ∃ (H : Host R) (T : ℕ) (π : 𝓞 H.E), T.Prime ∧ T ∈ H.levelPrimes ∧ (T ≠ H.pde ∧ T ≠ H.pde') ∧ (π : H.E) ∈ H.K ∧
        (π : H.E) * H.conj (π : H.E) = (T : H.E) ∧
        (π - 1) ∈ Ideal.span {((H.QS * H.q * H.d * (H.g 0 * H.g 1) ^ 2 : ℕ) : 𝓞 H.E)} ∧
        (∀ i, H.g i % (H.QS * H.q * H.d) = 1) ∧ Disjoint (Formalism.CyclotomicNorms.BB R.r (H.g 0)) (Formalism.CyclotomicNorms.BB R.r (H.g 1)) ∧
        H.TT = Finset.univ ∧ H.T2 = {0} ∧ H.ccK = ⊤ ∧ H.Lw = Lwv s ∧ H.splitBound = ⌊s.x ^ (eps / 5)⌋₊ ∧
        H.QS = 2 ^ (R.e + 2) ∧ UpperTheory.Top.WinPair eps s.x H.q H.d ∧
        Real.log ((H.QS : ℝ) * H.q * H.d) ≤ 3 * s.x ^ (eps / 5) * Real.log s.x ^ 2 ∧
        (∀ i, ((R.k : ℝ) * s.b) ^ 8 ≤ (H.g i : ℝ) ∧ (H.g i : ℝ) ≤ 2 * ((R.k : ℝ) * s.b) ^ 8 ∧ (H.g i : ℝ) ≤ s.b ^ 9) ∧
        s.b ^ (c * (R.m : ℝ)) ≤ (T : ℝ) ∧ (T : ℝ) ≤ s.b ^ (2 * c * (R.m : ℝ)) := by sorry
