-- Prove2me | Theorems.hex_20.hex_e5.Thm_GlobalTheory_h1f_generators_of_record
-- name    : GlobalTheory.h1f_generators_of_record
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:54:15.343352+00:00
-- url     : https://prove2.me/theorems/20e54fea-b1ac-5874-98db-29effd7097f1
-- title:
--   Global Theory: h1f generators of record
-- statement:
--   The Global Theory construction uses the h1f generators of record property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/H1fGeneratorsAll.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/H1fGeneratorsAll.lean#L10-L12

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_c1.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1fGeneratedLatticeStatement
import Definitions.hex_11.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1fGeneratorsAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory

theorem GlobalTheory.h1f_generators_of_record : ∀ D : D7, Formalism.MainNotions.RamifiedCoefficientChains.adm13 D := by sorry
