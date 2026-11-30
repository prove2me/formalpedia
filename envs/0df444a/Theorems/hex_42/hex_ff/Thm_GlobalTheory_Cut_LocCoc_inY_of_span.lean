-- Prove2me | Theorems.hex_42.hex_ff.Thm_GlobalTheory_Cut_LocCoc_inY_of_span
-- name    : GlobalTheory.Cut.LocCoc.inY_of_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:39:10.344125+00:00
-- url     : https://prove2.me/theorems/42ff3401-5f38-59e0-9d0f-2bbae7296992
-- title:
--   Loc Coc: in Y of span
-- statement:
--   The Loc Coc construction uses the in Y of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalisedGlobalCocyclesInLocalSpan.lean#L112-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalisedGlobalCocyclesInLocalSpan.lean#L112-L135

import Mathlib
import Definitions.hex_17.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LenCob
import Definitions.hex_d5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalisedGlobalCocyclesInLocalSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
open GlobalTheory GlobalTheory.Cut GlobalTheory.Cut.LocCoc
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (S : IdempotentChoiceData D.nd i)

theorem GlobalTheory.Cut.LocCoc.inY_of_span (z : S.X' → MatN D.nd i)
    (hz : z ∈ Submodule.span (D.nd.O i) (Set.range (yg D.nd r S))) : InY D.nd r S z := by sorry
