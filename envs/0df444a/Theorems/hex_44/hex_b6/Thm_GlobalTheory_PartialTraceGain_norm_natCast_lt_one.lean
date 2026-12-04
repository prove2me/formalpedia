-- Prove2me | Theorems.hex_44.hex_b6.Thm_GlobalTheory_PartialTraceGain_norm_natCast_lt_one
-- name    : GlobalTheory.PartialTraceGain.norm_natCast_lt_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T12:48:13.699226+00:00
-- url     : https://prove2.me/theorems/44b66fed-c83d-5f1c-a1c3-7c2e9d841273
-- title:
--   Partial Trace Gain: norm nat Cast lt one
-- statement:
--   The Partial Trace Gain construction uses the norm nat Cast lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormInertiaPartialTraceGeometricLe.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormInertiaPartialTraceGeometricLe.lean#L19-L22

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_77.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormInertiaPowPrimePowSubLeStatement
import Definitions.hex_5a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormGeomSumGaloisLeStatement
import Definitions.hex_b5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormInertiaPartialTraceGeometricLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PartialTraceGain

theorem GlobalTheory.PartialTraceGain.norm_natCast_lt_one (l : ℕ) [Fact l.Prime] : ‖((l : ℕ) : Om l)‖ < 1 := by sorry
