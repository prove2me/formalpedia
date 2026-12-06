-- Prove2me | Theorems.hex_3f.hex_94.Thm_P2M_GlobalTheory_BSP____pos_lt_one_ac0a289f26ff
-- name    : P2M_GlobalTheory_BSP____pos_lt_one_ac0a289f26ff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:41:14.586512+00:00
-- url     : https://prove2.me/theorems/3f94043c-fa35-5fb3-a96a-94f56abcc10a
-- title:
--   P2 M Global Theory BSP    pos lt one ac0a289f26ff: P2 M Global Theory BSP    pos lt one ac0a289f26ff
-- statement:
--   The P2 M Global Theory BSP    pos lt one ac0a289f26ff construction uses the P2 M Global Theory BSP    pos lt one ac0a289f26ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinPeriodIsUnitWittTiltAndNeZero.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinPeriodIsUnitWittTiltAndNeZero.lean#L32-L35

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_cd.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscToDiscInjectiveOfAdicBasisStatement
import Definitions.hex_85.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfAdicTopologicalBasisOverBreuilKisinStatement
import Definitions.hex_6f.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPeriodIsUnitWittTiltAndNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.BSP

theorem P2M_GlobalTheory_BSP____pos_lt_one_ac0a289f26ff {l : ℕ} [hl : Fact l.Prime] {K : FinExt l} (bk : BK K) : 0 < bk.ρ₀ ∧ bk.ρ₀ < 1 := by sorry

alias «GlobalTheory».«BSP».«ρ₀_pos_lt_one» := P2M_GlobalTheory_BSP____pos_lt_one_ac0a289f26ff
