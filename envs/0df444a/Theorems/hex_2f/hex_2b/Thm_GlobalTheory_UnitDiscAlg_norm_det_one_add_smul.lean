-- Prove2me | Theorems.hex_2f.hex_2b.Thm_GlobalTheory_UnitDiscAlg_norm_det_one_add_smul
-- name    : GlobalTheory.UnitDiscAlg.norm_det_one_add_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T21:26:47.492376+00:00
-- url     : https://prove2.me/theorems/2f2b2eba-1e4f-45fb-8fdb-8d7a3319123c
-- title:
--   Unit Disc Alg: norm det one add smul
-- statement:
--   The Unit Disc Alg construction uses the norm det one add smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UltrametricNormDetOneAddSmul.lean#L17-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UltrametricNormDetOneAddSmul.lean#L17-L46

import Mathlib
import Definitions.hex_8e.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CommOfBezout
import Definitions.hex_e8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UltrametricNormDetOneAddSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.UnitDiscAlg
open GlobalTheory GlobalTheory.UnitDiscAlg

theorem GlobalTheory.UnitDiscAlg.norm_det_one_add_smul (E : Type) [NontriviallyNormedField E] [IsUltrametricDist E] (n : ℕ)
    (x : Matrix (Fin n) (Fin n) E) (ϖ : E) (hϖ : ‖ϖ‖ < 1) (hx : ∀ i j, ‖x i j‖ ≤ 1) :
    ‖(1 + ϖ • x).det‖ = 1 := by sorry
