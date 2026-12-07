-- Prove2me | Theorems.hex_3c.hex_e5.Thm_GlobalTheory_KummerMove_not_mem_field
-- name    : GlobalTheory.KummerMove.not_mem_field
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:19:58.70823+00:00
-- url     : https://prove2.me/theorems/3ce54bbb-294c-5f3c-ab94-a150fb7207a2
-- title:
--   Kummer Move: not mem field
-- statement:
--   The Kummer Move construction uses the not mem field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGaloisElementMovingTiltedUniformizer.lean#L102-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGaloisElementMovingTiltedUniformizer.lean#L102-L120

import Mathlib
import Definitions.hex_4a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanOfPowMul
import Definitions.hex_60.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPowRamifiedUniformizerFieldZpow
import Definitions.hex_8c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisElementMovingTiltedUniformizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.KummerMove
variable {l : ℕ} [hl : Fact l.Prime]
variable {e : ℕ} [NeZero e]

theorem GlobalTheory.KummerMove.not_mem_field (a : ℕ) [NeZero a] (ϖ : PiSys l e) (z : Om l) (n : ℕ) (hz : z ^ l ^ n = 1) :
    ϖ.seq 1 * z ∉ (ϖ.field a).1 := by sorry
