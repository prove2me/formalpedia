-- Prove2me | Theorems.hex_42.hex_fb.Thm_Formalism_MainNotions_G_ColumnFamilies_joinVarsRingHom_comp_towerToPolynomialHom_eq_id
-- name    : Formalism.MainNotions.G.ColumnFamilies.joinVarsRingHom_comp_towerToPolynomialHom_eq_id
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:03:06.996317+00:00
-- url     : https://prove2.me/theorems/42fb1ad9-3080-5ec0-ba86-f5ab903f0d6e
-- title:
--   Column Families: join Vars Ring Hom comp tower To Polynomial Hom eq id
-- statement:
--   The Column Families construction uses the join Vars Ring Hom comp tower To Polynomial Hom eq id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/DisjointRestrictSupportOfDisjoint.lean#L72-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/DisjointRestrictSupportOfDisjoint.lean#L72-L83

import Definitions.hex_20.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_GlOperatorsFormRepresentation
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Definitions.hex_78.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_FormalSeriesConditionsB1ToB4
import Definitions.hex_b5.hex_74.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DisjointRestrictSupportOfDisjoint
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
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.LemmaBAlt
variable (R : Type) [CommRing R] (N r K : ℕ)

theorem Formalism.MainNotions.G.ColumnFamilies.joinVarsRingHom_comp_towerToPolynomialHom_eq_id : (joinVarsRingHom R N r K).comp (towerToPolynomialHom R N r K) = RingHom.id _ := by sorry
