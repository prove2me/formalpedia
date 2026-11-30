-- Prove2me | Theorems.hex_1d.hex_0b.Thm_GlobalTheory_Mem_An_JacobiMean_sum_primes_fiber
-- name    : GlobalTheory.Mem.An.JacobiMean.sum_primes_fiber
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:46:01.947788+00:00
-- url     : https://prove2.me/theorems/1d0ba9a6-4fb7-5434-91a4-187919428fda
-- title:
--   Jacobi Mean: sum primes fiber
-- statement:
--   The Jacobi Mean construction uses the sum primes fiber property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SquarefreePrimeSumExceptional.lean#L161-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SquarefreePrimeSumExceptional.lean#L161-L206

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_b4.hex_6d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsExcRat_5b5b692fee064c30
import Definitions.hex_df.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__PageThm_f2e9c9300440fc89
import Definitions.hex_8e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsJacobiSymEqNegOne
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardPrimesResidueGeRpow
import Definitions.hex_ba.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SquarefreePrimeSumExceptional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.An GlobalTheory.Mem.An.JacobiMean
open Formalism.HermitianLattices.GL2PrimeSums (Li Emain PP)

theorem GlobalTheory.Mem.An.JacobiMean.sum_primes_fiber (m₀ s a₀ n : ℕ) (hm : 0 < m₀) (hs : 0 < s) :
    ∑ p ∈ (Icc 1 n).filter (fun p => p.Prime ∧ p ≡ a₀ [MOD m₀]), (jacobiSym (p : ℤ) s : ℝ) =
      ∑ b ∈ cls m₀ s a₀, (jacobiSym (b : ℤ) s : ℝ) *
        (((Icc 1 n).filter (fun p => p.Prime ∧ p ≡ b [MOD m₀ * s])).card : ℝ) ∧
    ∑ b ∈ cls m₀ s a₀, (((Icc 1 n).filter (fun p => p.Prime ∧ p ≡ b [MOD m₀ * s])).card : ℝ) ≤
      (((Icc 1 n).filter (fun p => p.Prime ∧ p ≡ a₀ [MOD m₀])).card : ℝ) := by sorry
