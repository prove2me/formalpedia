-- Prove2me | Theorems.hex_04.hex_55.Thm_GlobalTheory_CompanionTheory_RgDsHilb_isKTypeOf_map_of_injOn
-- name    : GlobalTheory.CompanionTheory.RgDsHilb.isKTypeOf_map_of_injOn
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T16:45:14.938153+00:00
-- url     : https://prove2.me/theorems/04559c8d-b607-5640-bf5a-f61750d160a4
-- title:
--   Rg Ds Hilb: is KType Of map of inj On
-- statement:
--   The Rg Ds Hilb construction uses the is KType Of map of inj On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IrreducibleOfDiscreteSeriesDatum.lean#L14-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IrreducibleOfDiscreteSeriesDatum.lean#L14-L59

import Mathlib
import Definitions.hex_78.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_DiscreteSeriesHilbert_StepSqInt
import Definitions.hex_19.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleOfDiscreteSeriesDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgDsHilb
open ReciprocityTheory.ChartRestriction.DS PositivityTheory.RgDs PositivityTheory.RgDs.Hilb
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RgDsHilb.isKTypeOf_map_of_injOn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ε : Fin n → Bool} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {Λ : Fin n → ℝ} {S : Submodule ℂ H}
    (hS : Formalism.MainNotions.S.IsKTypeOf ε σ Λ S) (A : H →ₗ[ℂ] H)
    (hcomm : ∀ k ∈ Kset ε, ∀ v, σ k (A v) = A (σ k v))
    (hinj : ∀ w ∈ S, A w = 0 → w = 0) :
    Formalism.MainNotions.S.IsKTypeOf ε σ Λ (S.map A) := by sorry
