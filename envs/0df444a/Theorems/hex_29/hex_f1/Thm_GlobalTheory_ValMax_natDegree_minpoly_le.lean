-- Prove2me | Theorems.hex_29.hex_f1.Thm_GlobalTheory_ValMax_natDegree_minpoly_le
-- name    : GlobalTheory.ValMax.natDegree_minpoly_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:12:44.827964+00:00
-- url     : https://prove2.me/theorems/29f1d115-c4bd-4b9a-b1c0-5f44e37b5deb
-- title:
--   Val Max: nat Degree minpoly le
-- statement:
--   The Val Max construction uses the nat Degree minpoly le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NatDegreeMinpolyLe.lean#L140-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NatDegreeMinpolyLe.lean#L140-L145

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_b4.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NatDegreeMinpolyLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory GlobalTheory.ValMax
variable {Ω : Type} [Field Ω]
variable [Algebra ℚ Ω]

theorem GlobalTheory.ValMax.natDegree_minpoly_le {K L : Type} [Field K] [Field L] [Algebra K L]
    (F : IntermediateField K L) [FiniteDimensional K F] {x : L} (hx : x ∈ F) :
    (minpoly K x).natDegree ≤ Module.finrank K F := by sorry
