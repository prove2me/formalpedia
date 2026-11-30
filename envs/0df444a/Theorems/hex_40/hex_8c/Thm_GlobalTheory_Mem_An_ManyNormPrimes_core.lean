-- Prove2me | Theorems.hex_40.hex_8c.Thm_GlobalTheory_Mem_An_ManyNormPrimes_core
-- name    : GlobalTheory.Mem.An.ManyNormPrimes.core
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:19:39.952073+00:00
-- url     : https://prove2.me/theorems/408c5b3c-8d74-568e-813a-c915dc4274f4
-- title:
--   Many Norm Primes: core
-- statement:
--   The Many Norm Primes construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormPrimesDyadicLowerBound.lean#L29-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormPrimesDyadicLowerBound.lean#L29-L86

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_a7.hex_8a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__QuadraticHeckeZeroEstimates_ea9382cec28607a3
import Definitions.hex_dc.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormPrimesShortIntervalLowerStatement
import Definitions.hex_8e.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormPrimesDyadicLowerBound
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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.An GlobalTheory.Mem.An.ManyNormPrimes

theorem GlobalTheory.Mem.An.ManyNormPrimes.core (C₀ Cr cr c t B Y : ℝ) (hC₀ : 0 < C₀) (hCr : 0 < Cr) (hcr : 0 < cr) (hc : 0 < c)
    (ht : 10000 ≤ t) (htC : C₀ ≤ t) (h1 : Cr * Real.exp (-cr * t) ≤ 1 / 200)
    (h2 : 40 * Real.exp (-(1 / 20) * t) ≤ c) (hB : 1 < B) (hBt : Real.log B ≤ 8 * t ^ 2)
    (hY : 0 < Y) (hYt : 8 * t ^ 5 ≤ Real.log Y) :
    B ^ C₀ ≤ Y ∧ Formalism.HermitianLattices.GL2PrimeSums.rhoErr Cr cr B Y ≤ 1 / 100 ∧ B ^ (7 : ℝ) ≤ 1 * Y ^ ((1 : ℝ) / 3) ∧
      Y ^ ((9 : ℝ) / 10) ≤ c * 1 * B ^ (-6 : ℝ) * Y / Real.log Y := by sorry
