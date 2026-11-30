-- Prove2me | Theorems.hex_20.hex_c5.Thm_Formalism_MainNotions_G_ColumnFamilies_firstLettersLowerSet_of_restWord_restOne
-- name    : Formalism.MainNotions.G.ColumnFamilies.firstLettersLowerSet_of_restWord_restOne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:34:44.633481+00:00
-- url     : https://prove2.me/theorems/20c53bee-2618-550f-a27c-cfd4554bf222
-- title:
--   Column Families: first Letters Lower Set of rest Word rest One
-- statement:
--   The Column Families construction uses the first Letters Lower Set of rest Word rest One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/TorusComponentMemDominatedWeightPolynomials.lean#L259-L316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/TorusComponentMemDominatedWeightPolynomials.lean#L259-L316

import Definitions.hex_61.hex_c1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_RestSplit
import Definitions.hex_3c.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_TorusComponentMemDominatedWeightPolynomials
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
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory

theorem Formalism.MainNotions.G.ColumnFamilies.firstLettersLowerSet_of_restWord_restOne (D : Formalism.BasicNotions.D7) (hW : RestWord) (hO : RestOne) : Formalism.MainNotions.CovariantDegrees.FirstLettersLowerSet D := by sorry
