-- Prove2me | Theorems.hex_2b.hex_d7.Thm_GlobalTheory_QuotUnfBound_unfolded_rat_inv
-- name    : GlobalTheory.QuotUnfBound.unfolded_rat_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T16:32:58.416467+00:00
-- url     : https://prove2.me/theorems/2bd711ee-9d19-5ae8-bc19-f1d4ab8762f5
-- title:
--   Quot Unf Bound: unfolded rat inv
-- statement:
--   The Quot Unf Bound construction uses the unfolded rat inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WittUnfoldedIntegralLeCoreQuotientHeight.lean#L120-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WittUnfoldedIntegralLeCoreQuotientHeight.lean#L120-L137

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_ed.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldedBesselJacobiIntegralAbsLe
import Definitions.hex_6b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilRepresentationRationalTranslateSubstitution
import Definitions.hex_9e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedModelFormulasWittSourceProof
import Definitions.hex_58.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumDescendsToWittCoreOfExists
import Definitions.hex_ef.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OfRealQuotHeightPow
import Definitions.hex_15.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsWeilDatumHermitianPair
import Definitions.hex_02.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAdelicHeightOrthogonalEmbeddingLePow
import Definitions.hex_7a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapHandedFunctionVanishingPeriodInvariant
import Definitions.hex_4d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedCoordinatesOfThetaFunctionAreThetaFunctions
import Definitions.hex_29.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictionInvariantRationalLeviGL
import Definitions.hex_5d.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapIntegrableAndBoundedLinearForm
import Definitions.hex_dd.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittUnfoldedIntegralLeCoreQuotientHeight
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc
open scoped ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.QuotUnfBound
variable {D : D7}

theorem GlobalTheory.QuotUnfBound.unfolded_rat_inv {ψ : AddChar (AF D.host.F) ℂ} {V V₀ W : HSp D} {ρ : ℕ} (d : HypDec V V₀ ρ)
    {χV χW : (AE D)ˣ →* Circle} {om : Om V W} {om' : Om V₀ W} (hW : IsWeilDatumO ψ V W χV χW om)
    (hW' : IsWeilDatumO ψ V₀ W χV χW om') (vS : VolM D W.rank ρ) (vb : VolM D ρ V₀.rank) (vU : VolU D ρ)
    (vW : GlobalTheory.Unf.Vol W) (x₀ : Matrix (Fin W.rank) (Fin ρ) D.host.E) (G : GA D W → ℂ) {Φ : WO V W → ℂ}
    (hΦ : IsThetaFunO ψ V W Φ) (𝓑 : Set (GA D W)) {γ : GA D V₀} (hγ : γ ∈ GQ V₀) (g : GA D V₀) :
    ∫⁻ h in 𝓑, ‖G h‖ₑ * ∫⁻ u, ∫⁻ b in vb.𝓕,
        ‖d.mixS W ψ vS.μ vS.𝓕 (om (d.emb0 (γ * g), h) Φ) (rat x₀ ⬝ u.1.1) (rat x₀ ⬝ b)‖ₑ ∂vb.μ ∂vU.ν ∂vW.μ =
      ∫⁻ h in 𝓑, ‖G h‖ₑ * ∫⁻ u, ∫⁻ b in vb.𝓕,
        ‖d.mixS W ψ vS.μ vS.𝓕 (om (d.emb0 g, h) Φ) (rat x₀ ⬝ u.1.1) (rat x₀ ⬝ b)‖ₑ ∂vb.μ ∂vU.ν ∂vW.μ := by sorry
