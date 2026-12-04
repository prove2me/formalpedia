-- Prove2me | Theorems.hex_42.hex_ad.Thm_GlobalTheory_SchurExtCpt_mem_NA_of_blocks
-- name    : GlobalTheory.SchurExtCpt.mem_NA_of_blocks
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:31:25.31672+00:00
-- url     : https://prove2.me/theorems/42adc989-43f8-54a0-943d-ed393662c8c4
-- title:
--   Schur Ext Cpt: mem NA of blocks
-- statement:
--   The Schur Ext Cpt construction uses the mem NA of blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchurFunctionCompactSupportModuloUnipotent.lean#L85-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchurFunctionCompactSupportModuloUnipotent.lean#L85-L107

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_eb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurFunctionCompactSupportModuloUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.SchurExtCpt
open Matrix
variable {E : Type} [Field E] [NumberField E] {m r : ℕ}

theorem GlobalTheory.SchurExtCpt.mem_NA_of_blocks (uA : GA E (m + 1)) (uD : GA E (r + 1)) (huA : uA ∈ GlobalTheory.JSW.NA E (m + 1))
    (huD : uD ∈ GlobalTheory.JSW.NA E (r + 1)) (X : Matrix (Fin (m + 1)) (Fin (r + 1)) (Ad E)) (u : GA E (m + r + 1 + 1))
    (hu : (u : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)) =
      unblk (fromBlocks (uA : Matrix (Fin (m + 1)) (Fin (m + 1)) (Ad E)) X 0 (uD : Matrix (Fin (r + 1)) (Fin (r + 1)) (Ad E)))) :
    u ∈ GlobalTheory.JSW.NA E (m + r + 1 + 1) := by sorry
