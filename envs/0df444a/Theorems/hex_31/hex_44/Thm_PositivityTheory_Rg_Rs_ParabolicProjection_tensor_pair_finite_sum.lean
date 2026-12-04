-- Prove2me | Theorems.hex_31.hex_44.Thm_PositivityTheory_Rg_Rs_ParabolicProjection_tensor_pair_finite_sum
-- name    : PositivityTheory.Rg.Rs.ParabolicProjection.tensor_pair_finite_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:52:26.006952+00:00
-- url     : https://prove2.me/theorems/31443655-52ab-5852-9ef0-ad72d45d8c9f
-- title:
--   Parabolic Projection: tensor pair finite sum
-- statement:
--   The Parabolic Projection construction uses the tensor pair finite sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PProjA.lean#L60-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PProjA.lean#L60-L82

import Definitions.hex_c4.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_TwistedSlicesSquareIntegrable
import Definitions.hex_93.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermAuxiliaryStatementA
import Definitions.hex_c1.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicGLIwasawaDecompositionStandardParabolic
import Definitions.hex_a7.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PExpTwA
import Definitions.hex_71.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PProjA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.ParabolicProjection
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
variable {r s : ℕ}

theorem PositivityTheory.Rg.Rs.ParabolicProjection.tensor_pair_finite_sum {V₁ : Submodule ℂ (Sm E r)} {V₂ : Submodule ℂ (Sm E s)} {F : GA E r × GA E s → ℂ}
    (hF : F ∈ tens2 V₁ V₂) : ∃ (n : ℕ) (ψ₁ : Fin n → Sm E r) (ψ₂ : Fin n → Sm E s), (∀ i, ψ₁ i ∈ V₁) ∧ (∀ i, ψ₂ i ∈ V₂) ∧
      ∀ m, F m = ∑ i, (ψ₁ i).1 m.1 * (ψ₂ i).1 m.2 := by sorry
