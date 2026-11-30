-- Prove2me | Theorems.hex_48.hex_64.Thm_GlobalTheory_HeckeFamilyMatrices_ulF_eq_trOld
-- name    : GlobalTheory.HeckeFamilyMatrices.ulF_eq_trOld
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:06:50.801123+00:00
-- url     : https://prove2.me/theorems/486401c1-ba90-58a6-8bfe-6910bdc9bc4f
-- title:
--   Hecke Family Matrices: ul F eq tr Old
-- statement:
--   The Hecke Family Matrices construction uses the ul F eq tr Old property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeUlEqNebentypusOldformTraceSubDiag.lean#L7-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeUlEqNebentypusOldformTraceSubDiag.lean#L7-L41

import Definitions.hex_fe.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashToGLSmul
import Definitions.hex_a9.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUlEqNebentypusOldformTraceSubDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices

theorem GlobalTheory.HeckeFamilyMatrices.ulF_eq_trOld (N l : ℕ) (k : ℤ) (a b : ℤ) (h : (l : ℤ) * b - N * a = 1)
    (χ : DirichletCharacter ℂ N) (B : ℍ → ℂ) :
    0 < l → ChiInv k N N χ B → UlF k l B = χ (l : ZMod N) •
      (trOld k N l a b h (B ∣[k] toGL (dg l 1)) - B ∣[k] toGL (dg l 1)) := by sorry
