-- Prove2me | Theorems.hex_1a.hex_1b.Thm_GlobalTheory_FontaineAdmissibility_intersectionNumber_baseChange
-- name    : GlobalTheory.FontaineAdmissibility.intersectionNumber_baseChange
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:52:49.220705+00:00
-- url     : https://prove2.me/theorems/1a1ba238-9ce5-51a1-927e-71af5fa19332
-- title:
--   Fontaine Admissibility: intersection Number base Change
-- statement:
--   The Fontaine Admissibility construction uses the intersection Number base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DDeRhamEqDCrisOfUnramified.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DDeRhamEqDCrisOfUnramified.lean#L11-L13

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_c7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapDcrisEqDdRCrystallineUnramified
import Definitions.hex_5d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DDeRhamEqDCrisOfUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.FontaineAdmissibility

theorem GlobalTheory.FontaineAdmissibility.intersectionNumber_baseChange : ∀ D : D7, Formalism.MainNotions.TruncatedSeriesCountingBounds.adm15 D := by sorry
