-- Prove2me | Theorems.hex_37.hex_03.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_polySlash_mul
-- name    : GlobalTheory.HeckeFamilyMatrices.HkC.polySlash_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:07:36.663336+00:00
-- url     : https://prove2.me/theorems/3703d621-adba-5bb0-a3e0-f0f91d2695db
-- title:
--   Hk C: poly Slash mul
-- statement:
--   The Hk C construction uses the poly Slash mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeOperatorOnCocycleMapsCocycleCoboundaryConj.lean#L48-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeOperatorOnCocycleMapsCocycleCoboundaryConj.lean#L48-L59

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

theorem GlobalTheory.HeckeFamilyMatrices.HkC.polySlash_mul (h : Matrix (Fin 2) (Fin 2) ℤ) (m n : ℕ) (q r : ℂ[X]) (hq : q.natDegree ≤ m)
    (hr : r.natDegree ≤ n) : slP (m + n) h (q * r) = slP m h q * slP n h r := by sorry
