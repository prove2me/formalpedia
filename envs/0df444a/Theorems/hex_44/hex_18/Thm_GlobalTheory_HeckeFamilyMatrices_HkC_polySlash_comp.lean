-- Prove2me | Theorems.hex_44.hex_18.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_polySlash_comp
-- name    : GlobalTheory.HeckeFamilyMatrices.HkC.polySlash_comp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:07:36.918194+00:00
-- url     : https://prove2.me/theorems/44189de3-e111-553a-b0e2-fd1f7546a9c3
-- title:
--   Hk C: poly Slash comp
-- statement:
--   The Hk C construction uses the poly Slash comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeOperatorOnCocycleMapsCocycleCoboundaryConj.lean#L88-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeOperatorOnCocycleMapsCocycleCoboundaryConj.lean#L88-L104

import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_44.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorOnCocycleMapsCocycleCoboundaryConj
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
noncomputable section
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.HkC

theorem GlobalTheory.HeckeFamilyMatrices.HkC.polySlash_comp (w : ℕ) (g h : Matrix (Fin 2) (Fin 2) ℤ) (p : ℂ[X]) (hp : p.natDegree ≤ w) :
    slP w h (slP w g p) = slP w (g * h) p := by sorry
