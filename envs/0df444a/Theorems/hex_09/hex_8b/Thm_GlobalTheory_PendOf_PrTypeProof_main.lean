-- Prove2me | Theorems.hex_09.hex_8b.Thm_GlobalTheory_PendOf_PrTypeProof_main
-- name    : GlobalTheory.PendOf.PrTypeProof.main
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:53:01.028871+00:00
-- url     : https://prove2.me/theorems/098b0966-44f2-5818-bc73-bcaa91dd7011
-- title:
--   Pr Type Proof: main
-- statement:
--   The Pr Type Proof construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TypeSpaceProjectionEigenOfLocalisedFormsSection.lean#L22-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TypeSpaceProjectionEigenOfLocalisedFormsSection.lean#L22-L59

import Mathlib
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_4a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypeSpaceProjectionEigenOfLocalisedFormsSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.L2 NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial GlobalTheory.Pass GlobalTheory.PendOf
noncomputable section
open GlobalTheory GlobalTheory.PendOf GlobalTheory.PendOf.PrTypeProof

theorem GlobalTheory.PendOf.PrTypeProof.main : ∀ D : D7, (∀ i, Nonempty (Sec D i)) → PrType D := by sorry
