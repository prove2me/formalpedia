-- Prove2me | Theorems.hex_33.hex_2a.Thm_Formalism_MainNotions_G_ColumnFamilies_isotypicSum_inf_standardWordsOutside_eq_bot
-- name    : Formalism.MainNotions.G.ColumnFamilies.isotypicSum_inf_standardWordsOutside_eq_bot
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:01:37.826287+00:00
-- url     : https://prove2.me/theorems/332aa74a-05b6-551f-b7be-581ad0992f60
-- title:
--   Column Families: isotypic Sum inf standard Words Outside eq bot
-- statement:
--   The Column Families construction uses the isotypic Sum inf standard Words Outside eq bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/IsotypicSumInfStandardWordsOutsideEqBot.lean#L116-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/IsotypicSumInfStandardWordsOutsideEqBot.lean#L116-L128

import Definitions.hex_20.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_GlOperatorsFormRepresentation
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Definitions.hex_78.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_FormalSeriesConditionsB1ToB4
import Definitions.hex_7e.hex_42.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_IsotypicSumInfStandardWordsOutsideEqBot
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
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints Formalism.MainNotions.LemmaBAlt
variable (D : Formalism.BasicNotions.D7) (F : Type) [Field F] [CharZero F] {N m : ℕ} (LL : Letters (Fin N)) (i : Fin (N + 1))
  (pi : Set (Fin m → ℤ))
include D

theorem Formalism.MainNotions.G.ColumnFamilies.isotypicSum_inf_standardWordsOutside_eq_bot (hpi : DomLowerSet pi) (x : MvPolynomial (Fin N × Fin m) F) (hU : x ∈ standardWordsWeightOutside F LL i pi)
    (hT : x ∈ isotypicSumInitialLetters F LL i pi) : x = 0 := by sorry
