-- Prove2me | Theorems.hex_01.hex_cc.Thm_Formalism_MainNotions_N_K_Norm_IsConjM_charpoly_eq
-- name    : Formalism.MainNotions.N.K.Norm.IsConjM.charpoly_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:27:55.41353+00:00
-- url     : https://prove2.me/theorems/01cca6cb-a7e7-52ff-ac0b-58392b4e7ef0
-- title:
--   Is Conj M: charpoly eq
-- statement:
--   The Is Conj M construction uses the charpoly eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/GlobalIndexTheoremPlacesOfRNAdm.lean#L181-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/GlobalIndexTheoremPlacesOfRNAdm.lean#L181-L190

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

theorem Formalism.MainNotions.N.K.Norm.IsConjM.charpoly_eq {M M' : Γ → Matrix n n K} (h : IsConjM M M') (g : Γ) :
    (M' g).charpoly = (M g).charpoly := by sorry
