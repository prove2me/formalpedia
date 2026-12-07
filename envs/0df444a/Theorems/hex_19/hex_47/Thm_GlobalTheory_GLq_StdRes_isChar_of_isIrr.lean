-- Prove2me | Theorems.hex_19.hex_47.Thm_GlobalTheory_GLq_StdRes_isChar_of_isIrr
-- name    : GlobalTheory.GLq.StdRes.isChar_of_isIrr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:20:22.424273+00:00
-- url     : https://prove2.me/theorems/19474c8c-69bc-5c54-8abe-f4570c593717
-- title:
--   Std Res: is Char of is Irr
-- statement:
--   The Std Res construction uses the is Char of is Irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIrreducibleHarishChandraOfStdTraceNeZero.lean#L180-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIrreducibleHarishChandraOfStdTraceNeZero.lean#L180-L182

import Mathlib
import Definitions.hex_e3.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsLiftOfMemKO
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_9a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroInertia_36e5d1c092e6294f
import Definitions.hex_bc.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraInductionCharacterRestrictionDecomp
import Definitions.hex_98.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraFrobeniusReciprocity
import Definitions.hex_da.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetCharacterIrreducibleLabel
import Definitions.hex_07.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIrreducibleHarishChandraOfStdTraceNeZero
import Theorems.hex_74.hex_b8.Thm_GlobalTheory_CharDec_isChar_of_isIrr
import Theorems.hex_fe.hex_4e.Thm_GlobalTheory_GLq_LabelMul_isChar_of_isIrr
import Theorems.hex_3e.hex_e3.Thm_GlobalTheory_GLq_Label_isChar_of_isIrr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.StdRes
open GlobalTheory.GLq GlobalTheory.LevelType Formalism.MainNotions.ArithmeticCylinders
open scoped Classical

theorem GlobalTheory.GLq.StdRes.isChar_of_isIrr {G : Type} [Group G] {α : G → ℂ} (h : IsIrr α) : IsChar α := by sorry
