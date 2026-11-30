-- Prove2me | Theorems.hex_11.hex_e1.Thm_Formalism_MainNotions_DIV_HookProducts_HookProductWeightBounds_F_le
-- name    : Formalism.MainNotions.DIV.HookProducts.HookProductWeightBounds.F_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:31:30.110942+00:00
-- url     : https://prove2.me/theorems/11e1ee81-2cb5-4f57-a05c-e6788dbc77b1
-- title:
--   Hook Product Weight Bounds: F le
-- statement:
--   The Hook Product Weight Bounds construction uses the F le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/LwPNonneg.lean#L155-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/LwPNonneg.lean#L155-L204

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

theorem Formalism.MainNotions.DIV.HookProducts.HookProductWeightBounds.F_le (hFD : L.FDef) (hS : SizesAt L) (j : ℕ) (hj : j ∈ SizeData₂.lifts D) (w : D.what₂.places.Pl) :
    L.F j w ≤ gC L (16 * Formalism.MainNotions.DIV.Proofs.szPol L ^ 7 * L.sc.b) (D.what₂.places.resChar w) := by sorry
