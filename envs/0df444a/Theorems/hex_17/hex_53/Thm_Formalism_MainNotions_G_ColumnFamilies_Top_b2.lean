-- Prove2me | Theorems.hex_17.hex_53.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b2
-- name    : Formalism.MainNotions.G.ColumnFamilies.Top.b2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:15:32.055123+00:00
-- url     : https://prove2.me/theorems/175306e4-9cdc-59c7-b5db-b479840b4192
-- title:
--   Top: b2
-- statement:
--   The Top construction uses the b2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities.lean#L21-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities.lean#L21-L21

import Definitions.hex_64.hex_51.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_AdmissiblePolynomialBasisProv
import Definitions.hex_f9.hex_68.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_AdmissibleWordBasis
import Definitions.hex_ed.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_ToralGalois
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_BoundOneTwo
import Definitions.hex_3e.hex_6e.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_AdmFourteen
import Definitions.hex_3b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_AdmissibleLowerSetSpan
import Definitions.hex_21.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_AdmissibleExternalProduct
import Definitions.hex_33.hex_0d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LatticeGeneratedLowestWeight
import Definitions.hex_e7.hex_32.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SplittingThirdPartHolds
import Definitions.hex_ea.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_BrCore
import Definitions.hex_d2.hex_38.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_AdmissibleThmB1
import Definitions.hex_04.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_AdmissibleThmB2
import Definitions.hex_12.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_AdmissibleB7
import Definitions.hex_47.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_AdmissibleThmC3
import Definitions.hex_4a.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies Formalism.MainNotions.G.ColumnFamilies.Top
open Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.ColumnFamilies.Top.b2 (D : Formalism.BasicNotions.D7) : admB2 D := by sorry
