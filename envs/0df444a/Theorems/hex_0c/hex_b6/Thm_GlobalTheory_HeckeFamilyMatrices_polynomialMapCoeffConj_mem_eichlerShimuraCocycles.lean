-- Prove2me | Theorems.hex_0c.hex_b6.Thm_GlobalTheory_HeckeFamilyMatrices_polynomialMapCoeffConj_mem_eichlerShimuraCocycles
-- name    : GlobalTheory.HeckeFamilyMatrices.polynomialMapCoeffConj_mem_eichlerShimuraCocycles
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:06:46.748015+00:00
-- url     : https://prove2.me/theorems/0cb66270-6332-5d37-82ee-21094ae267ad
-- title:
--   Hecke Family Matrices: polynomial Map Coeff Conj mem eichler Shimura Cocycles
-- statement:
--   The Hecke Family Matrices construction uses the polynomial Map Coeff Conj mem eichler Shimura Cocycles property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EichlerShimuraConjCocyclesCoboundariesPeriodSmul.lean#L34-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EichlerShimuraConjCocyclesCoboundariesPeriodSmul.lean#L34-L40

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_bd.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerShimuraConjCocyclesCoboundariesPeriodSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices

theorem GlobalTheory.HeckeFamilyMatrices.polynomialMapCoeffConj_mem_eichlerShimuraCocycles (Γ : Subgroup SL(2, ℤ)) (w : ℕ) (z : Γ → ℂ[X]) (hz : z ∈ Z1 Γ w) : cj z ∈ Z1 Γ w := by sorry
