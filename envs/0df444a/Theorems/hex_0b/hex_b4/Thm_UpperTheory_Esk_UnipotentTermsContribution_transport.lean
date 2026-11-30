-- Prove2me | Theorems.hex_0b.hex_b4.Thm_UpperTheory_Esk_UnipotentTermsContribution_transport
-- name    : UpperTheory.Esk.UnipotentTermsContribution.transport
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:07:34.709584+00:00
-- url     : https://prove2.me/theorems/0bb4f1be-177f-4afa-8c22-54d44e2125d3
-- title:
--   Unipotent Terms Contribution: transport
-- statement:
--   The Unipotent Terms Contribution construction uses the transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/UnipotentTermsContributionProof.lean#L57-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/UnipotentTermsContributionProof.lean#L57-L113

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_1b.hex_4b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_UnipotentTermsContributionProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.UnipotentTermsContribution
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)

theorem UpperTheory.Esk.UnipotentTermsContribution.transport (hP : Pres (PG F) (volume : Measure D.Xs))
    {ι : Type} [Fintype ι] (k : I → ℕ) (a : ι → Gf) (T : ℝ)
    (hkk : ∀ (δ γ : PG F) y, D.kk k a (δ * γ * δ⁻¹) (δ • y) = D.kk k a γ y)
    (hLam : ∀ (γ δ : PG F) y, δ • y ∈ D.LamF T (δ * γ * δ⁻¹) ↔ y ∈ D.LamF T γ)
    (γ : PG F) (ω : D.Om) (δ γ' : PG F) (hγ' : δ * γ * δ⁻¹ = γ')
    (h : ∀ β : D.Xs → ℝ, IsCut (MulAction.stabilizer (PG F) ((γ', δ • ω) : D.Cj × D.Om)) β →
      Integrable (fun z => β z • (D.LamF T γ').indicator (D.kk k a γ') (δ • ω, z)) →
      ∫ z, β z • (D.LamF T γ').indicator (D.kk k a γ') (δ • ω, z) = 0)
    (β : D.Xs → ℝ) (hβ : IsCut (MulAction.stabilizer (PG F) ((γ, ω) : D.Cj × D.Om)) β)
    (hint : Integrable (fun z => β z • (D.LamF T γ).indicator (D.kk k a γ) (ω, z))) :
    ∫ z, β z • (D.LamF T γ).indicator (D.kk k a γ) (ω, z) = 0 := by sorry
