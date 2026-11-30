-- Prove2me | Theorems.hex_41.hex_0f.Thm_Formalism_MainNotions_G_ColumnFamilies_restJointDim
-- name    : Formalism.MainNotions.G.ColumnFamilies.restJointDim
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:30:02.742441+00:00
-- url     : https://prove2.me/theorems/410f6aee-f26c-59ce-b6ce-34b0035c79ab
-- title:
--   Column Families: rest Joint Dim
-- statement:
--   The Column Families construction uses the rest Joint Dim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SubProjectorProductMemStrict.lean#L255-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SubProjectorProductMemStrict.lean#L255-L335

import Definitions.hex_d9.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LowerSetTypesSpan
import Definitions.hex_af.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SubProjectorProductMemStrict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G.Joints

theorem Formalism.MainNotions.G.ColumnFamilies.restJointDim : RestJointDim := by sorry
