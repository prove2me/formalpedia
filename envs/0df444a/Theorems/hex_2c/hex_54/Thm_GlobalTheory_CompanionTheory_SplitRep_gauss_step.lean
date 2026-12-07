-- Prove2me | Theorems.hex_2c.hex_54.Thm_GlobalTheory_CompanionTheory_SplitRep_gauss_step
-- name    : GlobalTheory.CompanionTheory.SplitRep.gauss_step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:13:10.069896+00:00
-- url     : https://prove2.me/theorems/2c54b1c4-9e33-5168-b869-1550b32dc8fe
-- title:
--   Split Rep: gauss step
-- statement:
--   The Split Rep construction uses the gauss step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitRepresentationHypothesis.lean#L253-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitRepresentationHypothesis.lean#L253-L310

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_d0.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableCharMul
import Definitions.hex_62.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormUnitPair
import Definitions.hex_b4.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitRepresentationHypothesis
import Theorems.hex_8b.hex_27.Thm_GlobalTheory_CompanionTheory_SplitGauss_trace_swap
import Theorems.hex_2f.hex_61.Thm_GlobalTheory_CompanionTheory_WeilSplit_norm_pair
import Theorems.hex_d2.hex_25.Thm_GlobalTheory_CompanionTheory_WeilSplit_nsg_pair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitRep
open GlobalTheory.CompanionTheory.WeilSplit (norm_pair nsg_pair)
open GlobalTheory.CompanionTheory.SplitGauss (trace_swap)
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.SplitRep.gauss_step [CharZero F] {χ : AddChar F Circle} (hχ : Continuous χ) (hχ1 : χ ≠ 1) {Φ : F × F → ℂ}
    (hΦ : Φ ∈ SBE (F × F)) {a b c d : F} (hc : c ≠ 0) (hd : d ≠ 0) (hdet : a * d - b * c = 1) (z : F × F) :
    (((modulus c : ℝ)⁻¹ : ℝ) : ℂ) *
      ∫ v, (χ ((a * (z.1 * z.2) + d * (v.1 * v.2) - (v.1 * z.2 + v.2 * z.1)) / c) : ℂ) *
        FTs χ swapE (muS χ) Φ v ∂muS χ =
    (((modulus d : ℝ)⁻¹ : ℝ) : ℂ) *
      ∫ u, (χ ((-b * (z.1 * z.2) + c * (u.1 * u.2) - (u.1 * z.2 + u.2 * z.1)) / (-d)) : ℂ) * Φ u ∂muS χ := by sorry
