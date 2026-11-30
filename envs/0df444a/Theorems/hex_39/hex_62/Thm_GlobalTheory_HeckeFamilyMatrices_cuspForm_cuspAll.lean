-- Prove2me | Theorems.hex_39.hex_62.Thm_GlobalTheory_HeckeFamilyMatrices_cuspForm_cuspAll
-- name    : GlobalTheory.HeckeFamilyMatrices.cuspForm_cuspAll
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:08:13.669715+00:00
-- url     : https://prove2.me/theorems/39623571-0d18-582c-909d-857ff08c0018
-- title:
--   Hecke Family Matrices: cusp Form cusp All
-- statement:
--   The Hecke Family Matrices construction uses the cusp Form cusp All property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CuspFormIsCuspidalAtAllCuspsSL2.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CuspFormIsCuspidalAtAllCuspsSL2.lean#L7-L11

import Definitions.hex_fe.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashToGLSmul
import Definitions.hex_3e.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFormIsCuspidalAtAllCuspsSL2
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

theorem GlobalTheory.HeckeFamilyMatrices.cuspForm_cuspAll : ∀ (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (k : ℤ) (f : CuspForm Γ k), CuspAll k f := by sorry
