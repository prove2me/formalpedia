-- Prove2me | Theorems.hex_04.hex_31.Thm_GlobalTheory_CompanionTheory_Ar_Flat_det_adapted_eq_unit_mul_const
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.det_adapted_eq_unit_mul_const
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:51:09.498976+00:00
-- url     : https://prove2.me/theorems/043143d9-f339-5595-892e-913caa324d6f
-- title:
--   Flat: det adapted eq unit mul const
-- statement:
--   The Flat construction uses the det adapted eq unit mul const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/CmTypeValuationEmbedding.lean#L301-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/CmTypeValuationEmbedding.lean#L301-L302

import Mathlib
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
import Definitions.hex_66.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigCoordApply
import Definitions.hex_f6.hex_27.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StatementUnavailableOneStatement
import Definitions.hex_49.hex_71.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SumEigenProjectionsEqSelfStatement
import Definitions.hex_3d.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CmTypePolynomialVanishingCriterionStatement
import Definitions.hex_d5.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeSpanIntersectionBasisStatement
import Definitions.hex_c7.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeLatticeDualEigenDecompositionStatement
import Definitions.hex_0d.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualModuleConjugateEigenActionStatement
import Definitions.hex_be.hex_04.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ValuationLatticeMatrixReductionStatement
import Definitions.hex_71.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ConjugateEmbeddingsValuationRankBoundStatement
import Definitions.hex_0d.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CmTypeValuationEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open AlgebraicGeometry CategoryTheory Limits NumberField GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExG
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.det_adapted_eq_unit_mul_const : ∀ (E : Type) [Field E] [NumberField E] (V C : Type) [CommRing V] [IsDomain V] [ValuationRing V] [Field C] [CharZero C] [Algebra V C] [IsFractionRing V C] (bar : 𝓞 E ≃+* 𝓞 E) (σ σ' : E →+* C) (rk : (E →+* C) → ℕ) (p q : ℕ) (ν : Valuation C NNReal), ν.Integers V → (∃ ℓ : C, 0 < ν ℓ ∧ ν ℓ < 1) → (∀ (s : E →+* C) (a : 𝓞 E), s (a : E) ∈ (algebraMap V C).range) → Nat.card (E →+* C) = Module.finrank ℚ E → (∀ a : 𝓞 E, σ' (a : E) = σ (bar a : 𝓞 E)) → (∀ a, bar (bar a) = a) → ∃ γ : C, γ ≠ 0 ∧ ∀ (W : Type) [AddCommGroup W] [Module C W] [Module V W] [IsScalarTower V C W] [FiniteDimensional C W] (ρ : 𝓞 E →+* Module.End C W) (ρH : 𝓞 E →+* Module.End C (W × Module.Dual C W)) (HV : Submodule V (W × Module.Dual C W)) (Lie : Submodule V W) (x : Fin (p + q) → W × Module.Dual C W) (v : Fin p → W) (w : Fin q → W) (u : Fin (p + q) → W × Module.Dual C W) (A : Matrix (Fin (p + q)) (Fin (p + q)) C), (∀ a y, (ρH a y).1 = ρ a y.1) → (∀ a φ, ρH a (0, φ) = (0, φ ∘ₗ ρ (bar a))) → HV.map ((LinearMap.fst C W (Module.Dual C W)).restrictScalars V) = Lie → (∀ φ : Module.Dual C W, (0, φ) ∈ HV ↔ ∀ e ∈ Lie, φ e ∈ (algebraMap V C).range) → HT.IsFreeOn ρH HV x → (∀ s, Module.finrank C (HT.eigSp ρ s) = rk s) → LinearIndependent C v → Submodule.span V (Set.range v) = HT.eigSub ρ σ Lie → LinearIndependent C w → Submodule.span V (Set.range w) = HT.eigSub ρ σ' Lie → IsAdapted ρH σ v w u → LinearIndependent C (fun i => ∑ j, A i j • u j) → Submodule.span V (Set.range fun i => ∑ j, A i j • u j) = HT.eigQuot ρH σ HV → ∃ ε : Vˣ, A.det = algebraMap V C ε * γ := by sorry
