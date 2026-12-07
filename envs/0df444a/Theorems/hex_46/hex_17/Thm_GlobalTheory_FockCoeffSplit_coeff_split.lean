-- Prove2me | Theorems.hex_46.hex_17.Thm_GlobalTheory_FockCoeffSplit_coeff_split
-- name    : GlobalTheory.FockCoeffSplit.coeff_split
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:29:02.331406+00:00
-- url     : https://prove2.me/theorems/46173ded-5e99-56ee-84c7-02389c9e45cf
-- title:
--   Fock Coeff Split: coeff split
-- statement:
--   The Fock Coeff Split construction uses the coeff split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FockVectorPureTensorCoefficientSplitsTrivialPlac.lean#L94-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FockVectorPureTensorCoefficientSplitsTrivialPlac.lean#L94-L133

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_33.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsPureTensors
import Definitions.hex_2b.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepActsOnPureTensorsPlacewise
import Definitions.hex_0a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PureTensorInnerProductEqFinprodLocalInnerProduct
import Definitions.hex_9d.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaInnerProductHermitian
import Definitions.hex_b1.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockVectorPureTensorCoefficientSplitsTrivialPlac
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FockCoeffSplit

theorem GlobalTheory.FockCoeffSplit.coeff_split : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle) (om : OmT S T) (sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ) (sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)) (f₀ : WO S T → ℂ) (μ : Measure (WO S T)) (𝓕 : Set (WO S T)), IsWeilDatumO ψ S T χS χT om → IsInfFam θ → IsBase ψ θ S T sS sT ΛS ΛT f₀ → IsCovolOne (ratL T S) μ 𝓕 → ∀ (BS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ) (BT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ) (x : Place D → WO S T → ℂ), (∀ τ, x (.inr τ) = f₀) → ∀ (v : FinPl D) (P : MvPolynomial (FVar D T.rank S.rank) ℂ) (g : GA D S), gAt S (.inl v) g = 1 → ∃ C : ℂ, ∀ (x₁ x₂ : Place D → WO S T → ℂ) (f₁ f₂ : WO S T → ℂ), (∀ p, p ≠ .inl v → x₁ p = x p) → (∀ p, p ≠ .inl v → x₂ p = x p) → IsPure ψ θ S T sS sT ΛS ΛT μ 𝓕 f₀ x₁ f₁ → IsPure ψ θ S T sS sT ΛS ΛT μ 𝓕 f₀ x₂ f₂ → ipO μ 𝓕 (om (g, 1) (pureTensorO ψ θ S T sS sT BS BT f₁ P)) (pureTensorO ψ θ S T sS sT BS BT f₂ P) = C * ipO μ 𝓕 (x₁ (.inl v)) (x₂ (.inl v)) := by sorry
