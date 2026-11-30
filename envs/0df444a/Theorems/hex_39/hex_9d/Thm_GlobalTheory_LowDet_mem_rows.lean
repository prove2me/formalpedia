-- Prove2me | Theorems.hex_39.hex_9d.Thm_GlobalTheory_LowDet_mem_rows
-- name    : GlobalTheory.LowDet.mem_rows
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:50:53.486953+00:00
-- url     : https://prove2.me/theorems/399d7491-dc03-41cd-a0b3-8d3175236021
-- title:
--   Low Det: mem rows
-- statement:
--   The Low Det construction uses the mem rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DetNeZeroOfLowestFormNeZeroPresentation.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DetNeZeroOfLowestFormNeZeroPresentation.lean#L12-L14

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_71.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetMemSpanAdjugate
import Definitions.hex_75.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetNeZeroOfLowestFormNeZeroPresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.NewPrime
open GlobalTheory GlobalTheory.LowDet
variable {R m n : Type} [CommRing R]

theorem GlobalTheory.LowDet.mem_rows [Fintype m] (M : Matrix m n R) (v : n → R) : v ∈ what₂ M ↔ ∃ z, z ᵥ* M = v := by sorry
