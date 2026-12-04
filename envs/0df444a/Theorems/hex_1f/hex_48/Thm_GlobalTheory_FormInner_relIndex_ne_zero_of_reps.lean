-- Prove2me | Theorems.hex_1f.hex_48.Thm_GlobalTheory_FormInner_relIndex_ne_zero_of_reps
-- name    : GlobalTheory.FormInner.relIndex_ne_zero_of_reps
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:52:50.270545+00:00
-- url     : https://prove2.me/theorems/1f48e3e1-2a3b-5411-9bcd-b2f368120e77
-- title:
--   Form Inner: rel Index ne zero of reps
-- statement:
--   The Form Inner construction uses the rel Index ne zero of reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RelIndexNeZeroOfReps.lean#L35-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RelIndexNeZeroOfReps.lean#L35-L53

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_0f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelIndexNeZeroOfCover
import Definitions.hex_84.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumSmallerLevel
import Definitions.hex_dc.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteIndexConj
import Definitions.hex_7b.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteRationalConjMemBoundedCompact
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_c7.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelIndexNeZeroOfReps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain GlobalTheory.CoefDuty GlobalTheory.ClassPet
noncomputable section
open GlobalTheory GlobalTheory.FormInner
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}

theorem GlobalTheory.FormInner.relIndex_ne_zero_of_reps {J K : Subgroup (GAf L n)} (hJ : IsBounded J) (hle : K ≤ J) {T : Finset (GAf L n)}
    (hT : IsClassReps K T) : K.relIndex J ≠ 0 := by sorry
