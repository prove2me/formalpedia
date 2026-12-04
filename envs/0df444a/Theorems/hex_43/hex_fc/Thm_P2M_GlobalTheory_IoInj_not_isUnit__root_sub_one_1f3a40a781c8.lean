-- Prove2me | Theorems.hex_43.hex_fc.Thm_P2M_GlobalTheory_IoInj_not_isUnit__root_sub_one_1f3a40a781c8
-- name    : P2M_GlobalTheory_IoInj_not_isUnit__root_sub_one_1f3a40a781c8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:35:13.157172+00:00
-- url     : https://prove2.me/theorems/43fcc934-e57b-5906-8f94-be1c08ef2237
-- title:
--   P2 M Global Theory Io Inj not is Unit  root sub one 1f3a40a781c8: P2 M Global Theory Io Inj not is Unit  root sub one 1f3a40a781c8
-- statement:
--   The P2 M Global Theory Io Inj not is Unit  root sub one 1f3a40a781c8 construction uses the P2 M Global Theory Io Inj not is Unit  root sub one 1f3a40a781c8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachInclusionInjectiveSaturatedInter.lean#L299-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachInclusionInjectiveSaturatedInter.lean#L299-L312

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionInjectiveSaturatedInter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IoInj
open PowerSeries
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL

theorem P2M_GlobalTheory_IoInj_not_isUnit__root_sub_one_1f3a40a781c8 {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P) (s : ℕ) :
    ¬ IsUnit (AI.εroot s - 1) := by sorry

alias «GlobalTheory».«IoInj».«not_isUnit_εroot_sub_one» := P2M_GlobalTheory_IoInj_not_isUnit__root_sub_one_1f3a40a781c8
