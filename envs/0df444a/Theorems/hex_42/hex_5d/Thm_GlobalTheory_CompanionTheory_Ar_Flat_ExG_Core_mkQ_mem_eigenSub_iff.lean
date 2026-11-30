-- Prove2me | Theorems.hex_42.hex_5d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExG_Core_mkQ_mem_eigenSub_iff
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.ExG.Core.mkQ_mem_eigenSub_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:36:52.698656+00:00
-- url     : https://prove2.me/theorems/425d571c-be9b-5bbc-b4c0-e5b0ece94bf5
-- title:
--   Core: mk Q mem eigen Sub iff
-- statement:
--   The Core construction uses the mk Q mem eigen Sub iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ValuationLatticeMatrixReduction.lean#L97-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ValuationLatticeMatrixReduction.lean#L97-L150

import Mathlib
import Definitions.hex_66.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigCoordApply
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrAlphaDeterminantOrder
import Definitions.hex_c7.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ValuationLatticeMatrixReduction
import Theorems.hex_9a.hex_93.Thm_GlobalTheory_Div_kerFil

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open NumberField GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExG
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExG GlobalTheory.CompanionTheory.Ar.Flat.ExG.Core
variable {C : Type} [Field C] {w : Valuation C ℝ≥0} {S W : Type} [AddCommGroup W] [Module C W]
variable [Fintype S] [DecidableEq S] [Module w.valuationSubring W]
  [IsScalarTower w.valuationSubring C W]

theorem GlobalTheory.CompanionTheory.Ar.Flat.ExG.Core.mkQ_mem_eigenSub_iff (a : S → w.valuationSubring) (ha : Function.Injective a) (N : ℕ)
    (g : S → (Fin N → C) →ₗ[C] W) (τ : S) (L : Submodule w.valuationSubring W)
    (hind : ∀ f : S → Fin N → C, ∑ s, g s (f s) = 0 → ∀ s, g s (f s) = 0)
    (hL : ∀ y, y ∈ L ↔ y ∈ LinearMap.range (g τ) ∧ ∃ f ∈ freeLattice a N, ∑ s, g s (f s) = y)
    (z : Fin N → C) :
    (filSpace (kerFil a N g) τ).mkQ z ∈ eigenSub (lie (freeLattice a N) (kerFil a N g)) τ ↔
      g τ z ∈ L := by sorry
