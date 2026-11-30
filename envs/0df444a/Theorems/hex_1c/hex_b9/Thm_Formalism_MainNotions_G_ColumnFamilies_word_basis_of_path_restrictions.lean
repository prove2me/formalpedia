-- Prove2me | Theorems.hex_1c.hex_b9.Thm_Formalism_MainNotions_G_ColumnFamilies_word_basis_of_path_restrictions
-- name    : Formalism.MainNotions.G.ColumnFamilies.word_basis_of_path_restrictions
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:32:36.086579+00:00
-- url     : https://prove2.me/theorems/1cb91ceb-7be2-55f8-afcf-cecf5d2f4c17
-- title:
--   Column Families: word basis of path restrictions
-- statement:
--   The Column Families construction uses the word basis of path restrictions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/ExtendByZeroRestrictOfVanish.lean#L97-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/ExtendByZeroRestrictOfVanish.lean#L97-L125

import Definitions.hex_9f.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_PeBnOfLt
import Definitions.hex_de.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_ExtendByZeroRestrictOfVanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.ColumnFamilies.word_basis_of_path_restrictions (D : Formalism.BasicNotions.D7) (hT : RestPathTo) (hF : RestPathFrom) (hS : RestStd) (hP : RestPsi)
    (hPol : RestPol) : Formalism.MainNotions.CovariantDegrees.PathBasisOverRing D := by sorry
