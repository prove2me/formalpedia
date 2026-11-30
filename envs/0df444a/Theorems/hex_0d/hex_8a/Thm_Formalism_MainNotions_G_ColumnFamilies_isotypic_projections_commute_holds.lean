-- Prove2me | Theorems.hex_0d.hex_8a.Thm_Formalism_MainNotions_G_ColumnFamilies_isotypic_projections_commute_holds
-- name    : Formalism.MainNotions.G.ColumnFamilies.isotypic_projections_commute_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:37:48.486144+00:00
-- url     : https://prove2.me/theorems/0d8a0baa-a95d-4fa3-8c9f-efe9f0dd0cf9
-- title:
--   Column Families: isotypic projections commute holds
-- statement:
--   The Column Families construction uses the isotypic projections commute holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/LiePolarizationDerEqZeroOfDisjoint.lean#L281-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/LiePolarizationDerEqZeroOfDisjoint.lean#L281-L283

import Definitions.hex_d9.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LowerSetTypesSpan
import Definitions.hex_f9.hex_68.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_AdmissibleWordBasis
import Definitions.hex_bd.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_GeneratedWeightLemmaOfReducibility
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Definitions.hex_c1.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ContravariantOrthogonalityHolds
import Definitions.hex_7c.hex_66.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorSelfAdjoint
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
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
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints

theorem Formalism.MainNotions.G.ColumnFamilies.isotypic_projections_commute_holds (D : Formalism.BasicNotions.D7) : Formalism.MainNotions.CovariantDegrees.TypeDecompositionsCommute D := by sorry
