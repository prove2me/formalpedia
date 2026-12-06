-- Prove2me | Theorems.hex_3c.hex_ab.Thm_GlobalTheory_PMon_Ram_senFinite_of_noTower
-- name    : GlobalTheory.PMon.Ram.senFinite_of_noTower
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:25:42.357517+00:00
-- url     : https://prove2.me/theorems/3cab50ce-2633-5785-a207-57ee166860c2
-- title:
--   Ram: sen Finite of no Tower
-- statement:
--   The Ram construction uses the sen Finite of no Tower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SenFiniteOfNoTower.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SenFiniteOfNoTower.lean#L12-L19

import Mathlib
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_9b.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCongruenceFiltrationGaloisRepStatement
import Definitions.hex_3a.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteImageOfTrivialOnOpenStatement
import Definitions.hex_af.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CongrFiltrationDetectingCharactersCoboundaryStatement
import Definitions.hex_06.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenFiniteOfNoTower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Ram

theorem GlobalTheory.PMon.Ram.senFinite_of_noTower (hNT : NoTower) : SenFinite := by sorry
