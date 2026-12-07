-- Prove2me | Theorems.hex_31.hex_bc.Thm_GlobalTheory_CompanionTheory_RankinTestVector_sum_affine
-- name    : GlobalTheory.CompanionTheory.RankinTestVector.sum_affine
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:29.264489+00:00
-- url     : https://prove2.me/theorems/31bc240d-ec23-5af4-8834-d048a604c197
-- title:
--   Rankin Test Vector: sum affine
-- statement:
--   The Rankin Test Vector construction uses the sum affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformMultiplicityOne.lean#L257-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformMultiplicityOne.lean#L257-L292

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_d9.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRightTranslation
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefined
import Definitions.hex_f1.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLinearity
import Definitions.hex_0c.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformMultiplicityOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinTestVector
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.RankinTestVector.sum_affine {ϖ : Fˣ} {B : Finset F} (hB : Ad3.R.Reps ϖ B) {u : Fˣ} (hu : ord (u : F) = 0)
    {c : F} (hc : c ∈ 𝒪[F]) (G : F → ℂ) (hG : ∀ t, ∀ s ∈ valBall F 1, G (t + s) = G t) :
    ∑ b ∈ B, G (c + u * b) = ∑ b ∈ B, G b := by sorry
