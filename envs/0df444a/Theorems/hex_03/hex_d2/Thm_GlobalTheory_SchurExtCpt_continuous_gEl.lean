-- Prove2me | Theorems.hex_03.hex_d2.Thm_GlobalTheory_SchurExtCpt_continuous_gEl
-- name    : GlobalTheory.SchurExtCpt.continuous_gEl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:31:38.965579+00:00
-- url     : https://prove2.me/theorems/03d20b4f-49e0-529a-9145-c7361cb0e9ff
-- title:
--   Schur Ext Cpt: continuous g El
-- statement:
--   The Schur Ext Cpt construction uses the continuous g El property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchurFunctionCompactSupportModuloUnipotent.lean#L64-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchurFunctionCompactSupportModuloUnipotent.lean#L64-L83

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

theorem GlobalTheory.SchurExtCpt.continuous_gEl :
    Continuous fun z : GA E (m + 1) × GA E (r + 1) × Matrix (Fin (r + 1)) (Fin (m + 1)) (Ad E) => gEl z.1 z.2.1 z.2.2 := by sorry
