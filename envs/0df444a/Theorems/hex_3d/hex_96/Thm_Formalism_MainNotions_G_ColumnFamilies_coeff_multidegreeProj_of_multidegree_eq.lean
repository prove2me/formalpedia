-- Prove2me | Theorems.hex_3d.hex_96.Thm_Formalism_MainNotions_G_ColumnFamilies_coeff_multidegreeProj_of_multidegree_eq
-- name    : Formalism.MainNotions.G.ColumnFamilies.coeff_multidegreeProj_of_multidegree_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:01:35.02907+00:00
-- url     : https://prove2.me/theorems/3d96168b-9385-56a0-b3cf-b4e5e1a58081
-- title:
--   Column Families: coeff multidegree Proj of multidegree eq
-- statement:
--   The Column Families construction uses the coeff multidegree Proj of multidegree eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/IsotypicSumInfStandardWordsOutsideEqBot.lean#L17-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/IsotypicSumInfStandardWordsOutsideEqBot.lean#L17-L33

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
variable {K : Type*} [Field K] {ι : Type*} {r : ℕ}

theorem Formalism.MainNotions.G.ColumnFamilies.coeff_multidegreeProj_of_multidegree_eq (d : ι → ℕ) (H : MvPolynomial (ι × Fin r) K) (m : ι × Fin r →₀ ℕ)
    (h : ∀ i, multideg m i = d i) : coeff m (polProj K d H) = coeff m H := by sorry
