-- Prove2me | Theorems.hex_28.hex_36.Thm_GlobalTheory_mem_placesOver_of_inducesW
-- name    : GlobalTheory.mem_placesOver_of_inducesW
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:36:47.766841+00:00
-- url     : https://prove2.me/theorems/2836c078-83aa-5c42-a858-90b50c162ca1
-- title:
--   Global Theory: mem places Over of induces W
-- statement:
--   The Global Theory construction uses the mem places Over of induces W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisRepWeilJumps.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisRepWeilJumps.lean#L14-L19

import Mathlib
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_61.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepWeilJumps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory
open Formalism.MainNotions.SumRepresentations.At

theorem GlobalTheory.mem_placesOver_of_inducesW (D : D7) (i : D.nd.Loc) (τ : D.host.E →+* Qbar (D.nd.l i)) (w : PlE D.host)
    (h : InducesW D.nd i τ w) : w ∈ placesOver D.host.E (D.nd.l i) := by sorry
