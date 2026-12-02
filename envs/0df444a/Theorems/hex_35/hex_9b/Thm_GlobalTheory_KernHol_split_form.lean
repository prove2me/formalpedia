-- Prove2me | Theorems.hex_35.hex_9b.Thm_GlobalTheory_KernHol_split_form
-- name    : GlobalTheory.KernHol.split_form
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T12:06:22.685396+00:00
-- url     : https://prove2.me/theorems/359b8fde-cb52-5cda-9e8d-d5c95bda879e
-- title:
--   Kern Hol: split form
-- statement:
--   The Kern Hol construction uses the split form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/RealPlaceKernelHolomorphicWeightRowHighest.lean#L113-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/RealPlaceKernelHolomorphicWeightRowHighest.lean#L113-L141

import Mathlib
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_a9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivVanishesOfTranslationInvariance
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_93.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumPrincipalTorusAtOrthonormalFrame
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPlaceKernelHolomorphicWeightRowHighest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.KernHol
noncomputable section
variable {r : ℕ}

theorem GlobalTheory.KernHol.split_form {p q : ℕ} (hr : p + q = r) (N M : Matrix (Fin r) (Fin r) ℂ) (t : ℂ)
    (h : t • (diagonal (fun a : Fin r => (-(sgn p a : ℝ) : ℂ)) * N +
      N * diagonal (fun a : Fin r => (-(sgn p a : ℝ) : ℂ))) = M) (α β : Fin r → ℂ) :
    t * (β ⬝ᵥ N *ᵥ α) = -(1 / 2) * (β ⬝ᵥ M *ᵥ fun a => if (a : ℕ) < p then α a else -α a) +
      t * (∑ i, ∑ j, N (rowIdx hr (.inl i)) (rowIdx hr (.inr j)) * β (rowIdx hr (.inl i)) *
        α (rowIdx hr (.inr j))) +
      t * (∑ i, ∑ j, N (rowIdx hr (.inr j)) (rowIdx hr (.inl i)) * α (rowIdx hr (.inl i)) *
        β (rowIdx hr (.inr j))) := by sorry
