-- Prove2me | Theorems.hex_45.hex_71.Thm_Formalism_MainNotions_N_K_Norm_IsConjM_eigen
-- name    : Formalism.MainNotions.N.K.Norm.IsConjM.eigen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:27:50.89348+00:00
-- url     : https://prove2.me/theorems/4571e2ed-6d8d-5f75-94a3-e9884da4203b
-- title:
--   Is Conj M: eigen
-- statement:
--   The Is Conj M construction uses the eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/GlobalIndexTheoremPlacesOfRNAdm.lean#L202-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/GlobalIndexTheoremPlacesOfRNAdm.lean#L202-L210

import Definitions.hex_b7.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingDataOfIdempotents
import Definitions.hex_ed.hex_8f.Def_Formalism_AdmissibleDesigns_InvariantsEqBotIff
import Definitions.hex_58.hex_41.Def_Formalism_AdmissibleDesigns_GlobalIndexTheoremPlacesOfRNAdm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Norm
variable {Γ : Type} {K : Type} [CommRing K] {n : Type} [Fintype n] [DecidableEq n]

theorem Formalism.MainNotions.N.K.Norm.IsConjM.eigen {M M' : Γ → Matrix n n K} (h : IsConjM M M') (c : Γ → K)
    (hu : ∃ u : n → K, u ≠ 0 ∧ ∀ g, (M' g).mulVec u = c g • u) :
    ∃ u : n → K, u ≠ 0 ∧ ∀ g, (M g).mulVec u = c g • u := by sorry
