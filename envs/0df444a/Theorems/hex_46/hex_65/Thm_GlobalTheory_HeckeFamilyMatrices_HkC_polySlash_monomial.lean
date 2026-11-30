-- Prove2me | Theorems.hex_46.hex_65.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_polySlash_monomial
-- name    : GlobalTheory.HeckeFamilyMatrices.HkC.polySlash_monomial
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:07:34.358037+00:00
-- url     : https://prove2.me/theorems/4665662e-2f65-5614-af73-de6e1644fb40
-- title:
--   Hk C: poly Slash monomial
-- statement:
--   The Hk C construction uses the poly Slash monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeOperatorOnCocycleMapsCocycleCoboundaryConj.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeOperatorOnCocycleMapsCocycleCoboundaryConj.lean#L21-L26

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

theorem GlobalTheory.HeckeFamilyMatrices.HkC.polySlash_monomial (w : ℕ) (g : Matrix (Fin 2) (Fin 2) ℤ) (k : ℕ) (c : ℂ) (hk : k ≤ w) :
    slP w g (monomial k c) = C c * (lA g ^ k * lB g ^ (w - k)) := by sorry
