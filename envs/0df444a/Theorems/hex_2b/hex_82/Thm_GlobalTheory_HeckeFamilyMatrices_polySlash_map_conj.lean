-- Prove2me | Theorems.hex_2b.hex_82.Thm_GlobalTheory_HeckeFamilyMatrices_polySlash_map_conj
-- name    : GlobalTheory.HeckeFamilyMatrices.polySlash_map_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:04:47.189895+00:00
-- url     : https://prove2.me/theorems/2b82bc1f-cdb9-583d-ae6a-cbd6728df619
-- title:
--   Hecke Family Matrices: poly Slash map conj
-- statement:
--   The Hecke Family Matrices construction uses the poly Slash map conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EichlerShimuraConjCocyclesCoboundariesPeriodSmul.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EichlerShimuraConjCocyclesCoboundariesPeriodSmul.lean#L9-L14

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

theorem GlobalTheory.HeckeFamilyMatrices.polySlash_map_conj (w : ℕ) (g : Matrix (Fin 2) (Fin 2) ℤ) (p : ℂ[X]) :
    (slP w g p).map (starRingEnd ℂ) = slP w g (p.map (starRingEnd ℂ)) := by sorry
