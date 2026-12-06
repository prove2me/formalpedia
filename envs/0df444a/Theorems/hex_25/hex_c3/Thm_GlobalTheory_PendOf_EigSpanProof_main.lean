-- Prove2me | Theorems.hex_25.hex_c3.Thm_GlobalTheory_PendOf_EigSpanProof_main
-- name    : GlobalTheory.PendOf.EigSpanProof.main
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:17:38.699846+00:00
-- url     : https://prove2.me/theorems/25c3e515-e6c0-50ec-91af-669a787ca258
-- title:
--   Eig Span Proof: main
-- statement:
--   The Eig Span Proof construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CentralActsOnHeckeEigenspaceOfTypeSections.lean#L224-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CentralActsOnHeckeEigenspaceOfTypeSections.lean#L224-L237

import Mathlib
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_4a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypeSpaceProjectionEigenOfLocalisedFormsSection
import Definitions.hex_f8.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralActsOnHeckeEigenspaceOfTypeSections
import Theorems.hex_09.hex_8b.Thm_GlobalTheory_PendOf_PrTypeProof_main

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
open GlobalTheory GlobalTheory.PendOf GlobalTheory.PendOf.EigSpanProof
variable {D : D7}

theorem GlobalTheory.PendOf.EigSpanProof.main : ∀ (D : D7) (P : PairedCharacterCondition.Pend D), (∀ i, Nonempty (Sec D i)) → OnMtPreservesTypeV D → EigSpan P := by sorry
