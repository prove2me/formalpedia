-- Prove2me | Theorems.hex_45.hex_b4.Thm_P2M_Formalism_MainNotions_DIV_HookProducts_HookProductWeightBounds_logWeight_nonneg__d57cd88fdd3f
-- name    : P2M_Formalism_MainNotions_DIV_HookProducts_HookProductWeightBounds_logWeight_nonneg__d57cd88fdd3f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:03:17.136077+00:00
-- url     : https://prove2.me/theorems/45b4b9ac-a00d-5786-870c-a38851ac78c2
-- title:
--   P2 M Formalism Main Notions DIV Hook Products Hook Product Weight Bounds log Weight nonneg  d57cd88fdd3f: P2 M Formalism Main Notions DIV Hook Products Hook Product Weight Bounds log Weight nonneg  d5
-- statement:
--   The P2 M Formalism Main Notions DIV Hook Products Hook Product Weight Bounds log Weight nonneg  d57cd88fdd3f construction uses the P2 M Formalism Main Notions DIV Hook Products Hook Product Weight Bounds log Weight nonneg  d57cd88fdd3f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/LwPNonneg.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/LwPNonneg.lean#L24-L26

import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_08.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_JointsLit
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_FirstTermSizeBound
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_43.hex_3d.Def_Formalism_SharpRestriction_Divisibility_HookProducts_CardLiftsEq
import Definitions.hex_38.hex_bf.Def_Formalism_SharpRestriction_Divisibility_HookProducts_LwPNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.HookProductWeightBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.DIV.Proofs.HHParts
variable {D : D7} {L : SizeData₂ D}

theorem P2M_Formalism_MainNotions_DIV_HookProducts_HookProductWeightBounds_logWeight_nonneg__d57cd88fdd3f (w : D.what₂.places.Pl) : 0 ≤ SizeData₂.lwP w := by sorry

alias «Formalism».«MainNotions».«DIV».«HookProducts».«HookProductWeightBounds».«logWeight_nonneg'» := P2M_Formalism_MainNotions_DIV_HookProducts_HookProductWeightBounds_logWeight_nonneg__d57cd88fdd3f
