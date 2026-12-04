-- Prove2me | Theorems.hex_0c.hex_3e.Thm_GlobalTheory_ProductForm_factorSpace_le
-- name    : GlobalTheory.ProductForm.factorSpace_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:49:07.611534+00:00
-- url     : https://prove2.me/theorems/0c3e007d-d002-5f3e-83ab-f19026deb068
-- title:
--   Product Form: factor Space le
-- statement:
--   The Product Form construction uses the factor Space le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LsumMapDomainSome.lean#L207-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LsumMapDomainSome.lean#L207-L254

import Mathlib
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_eb.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LsumMapDomainSome
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm
open GlobalTheory GlobalTheory.ProductForm
variable {ι Pr Pi κ : Type} [AddCommGroup Pr] [Module ℂ Pr] [AddCommGroup Pi] [Module ℂ Pi]
variable {Q V Q' V' : Type} [AddCommGroup Q] [Module ℂ Q] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Q'] [Module ℂ Q'] [AddCommGroup V'] [Module ℂ V']

theorem GlobalTheory.ProductForm.factorSpace_le (ρ : ι → Module.End ℂ Pr) (σ : ι → Module.End ℂ Pi)
    (hirr : ∀ N : Submodule ℂ Pr, (∀ i, ∀ x ∈ N, ρ i x ∈ N) → N = ⊥ ∨ N = ⊤)
    (hschur : ∀ T : Module.End ℂ Pr, (∀ i, T * ρ i = ρ i * T) → ∃ c : ℂ, T = c • 1)
    (q : Q →ₗ[ℂ] Pr) (β : V →ₗ[ℂ] Q →ₗ[ℂ] Pi) (S : Submodule ℂ V)
    (q' : Q' →ₗ[ℂ] Pr) (β' : V' →ₗ[ℂ] Q' →ₗ[ℂ] Pi) (S' : Submodule ℂ V')
    (hS' : ∀ f ∈ S', ∃ φ : Pr →ₗ[ℂ] Pi, (∀ i, φ ∘ₗ ρ i = σ i ∘ₗ φ) ∧ β' f = φ ∘ₗ q')
    (hspan' : Submodule.span ℂ {y | ∃ f ∈ S', ∃ P, y = β' f P} = ⊤) :
    factorSpace ρ σ q β S ≤ factorSpace ρ σ q' β' S' := by sorry
