-- Prove2me | Theorems.hex_00.hex_be.Thm_Formalism_MainNotions_GramProductBounds_gram_flag_family_of_identity
-- name    : Formalism.MainNotions.GramProductBounds.gram_flag_family_of_identity
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:06:23.552144+00:00
-- url     : https://prove2.me/theorems/00be0bb2-dcd4-539f-a679-2ccb4bcd41e1
-- title:
--   Gram Product Bounds: gram flag family of identity
-- statement:
--   The Gram Product Bounds construction uses the gram flag family of identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/GramProductLeHeightBoundTwo.lean#L162-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/GramProductLeHeightBoundTwo.lean#L162-L164

import Definitions.hex_2c.hex_3d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramFlagFamilyOfPositive
import Definitions.hex_e2.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramProductLeHeightBoundTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.GramProductBounds
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.LatticeGluingRadicals
  Formalism.MainNotions.BridgeLemma₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.GramProductBounds.gram_flag_family_of_identity (hI : LatticeIdentityGeneric) {eps : ℝ} (Fm : FamP eps) (Cg cb Cu cT CT C0 A : ℝ) :
    FamilyGenericTermDetProductBound Fm Cg cb Cu cT CT C0 A := by sorry
