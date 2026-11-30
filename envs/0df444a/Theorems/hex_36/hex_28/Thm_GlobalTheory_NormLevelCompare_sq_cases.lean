-- Prove2me | Theorems.hex_36.hex_28.Thm_GlobalTheory_NormLevelCompare_sq_cases
-- name    : GlobalTheory.NormLevelCompare.sq_cases
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:35:11.912001+00:00
-- url     : https://prove2.me/theorems/3628e860-58da-52ba-b8f5-0d52343a2ab4
-- title:
--   Norm Level Compare: sq cases
-- statement:
--   The Norm Level Compare construction uses the sq cases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L445-L449
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L445-L449

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NormLevelCompare

theorem GlobalTheory.NormLevelCompare.sq_cases {d : ℕ} {z : ℂ} (hz : z ^ 2 = -(d : ℂ)) :
    z = Complex.I * (Real.sqrt d : ℂ) ∨ z = -(Complex.I * (Real.sqrt d : ℂ)) := by sorry
