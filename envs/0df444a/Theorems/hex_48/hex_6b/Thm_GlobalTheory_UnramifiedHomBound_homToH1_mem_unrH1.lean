-- Prove2me | Theorems.hex_48.hex_6b.Thm_GlobalTheory_UnramifiedHomBound_homToH1_mem_unrH1
-- name    : GlobalTheory.UnramifiedHomBound.homToH1_mem_unrH1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:22:50.789587+00:00
-- url     : https://prove2.me/theorems/486b86b0-a79a-54de-8399-2f58ded0487a
-- title:
--   Unramified Hom Bound: hom To H1 mem unr H1
-- statement:
--   The Unramified Hom Bound construction uses the hom To H1 mem unr H1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedHomsBoundedByClassNumberOfArtin.lean#L28-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedHomsBoundedByClassNumberOfArtin.lean#L28-L38

import Mathlib
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_b8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedGaloisHomsBoundedClassNumberOfArtinRecStatement
import Definitions.hex_a5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedHomsBoundedByClassNumberOfArtin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory GlobalTheory.UnramifiedHomBound

theorem GlobalTheory.UnramifiedHomBound.homToH1_mem_unrH1 {O G M : Type} [CommRing O] [Group G] [AddCommGroup M] [Module O M]
    (U : Submodule O (G → M)) (hU : ∀ c ∈ U, ∀ g h, c (g * h) = c g + c h) (I : Subgroup G)
    (c : U) (hc : ∀ g ∈ I, (c : G → M) g = 0) :
    homToH1 U hU c ∈ RepresentationBoundsCohomology.BR.unrH1 (Representation.trivial O G M) I := by sorry
