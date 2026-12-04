-- Prove2me | Theorems.hex_0f.hex_a4.Thm_GlobalTheory_PendOf_SecProof_main
-- name    : GlobalTheory.PendOf.SecProof.main
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:33:47.248616+00:00
-- url     : https://prove2.me/theorems/0fa4e1cb-b6b6-557e-b42e-ec8b0d59de2f
-- title:
--   Sec Proof: main
-- statement:
--   The Sec Proof construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyLocalisedFormsTypeSectionHecke.lean#L112-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyLocalisedFormsTypeSectionHecke.lean#L112-L280

import Mathlib
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_74.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypeSpaceProjectionToPointEigenspaces
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_9c.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyLocalisedFormsTypeSectionHecke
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
open GlobalTheory GlobalTheory.PendOf GlobalTheory.PendOf.SecProof
open GlobalTheory.EtaJoin.TypeTieProof Formalism.L2.NG Formalism.AUTREP ReciprocityTheory.Aut
set_option maxHeartbeats 1600000

theorem GlobalTheory.PendOf.SecProof.main : ∀ (D : D7) (M : MtFam D) (i : D.nd.Loc), HeckeTied D M → HeckeRational D M → AVTied D M →
    GlobalTheory.EtaJoin.SplitUnif D → GlobalTheory.EtaJoin.HeckeScalar M i → Nonempty (Sec D i) := by sorry
