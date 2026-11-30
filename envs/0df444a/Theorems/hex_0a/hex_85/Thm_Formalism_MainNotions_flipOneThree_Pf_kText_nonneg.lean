-- Prove2me | Theorems.hex_0a.hex_85.Thm_Formalism_MainNotions_flipOneThree_Pf_kText_nonneg
-- name    : Formalism.MainNotions.flipOneThree.Pf.kText_nonneg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:00:33.936775+00:00
-- url     : https://prove2.me/theorems/0a856ddd-7fe7-5c3f-9ed4-3ba26a599763
-- title:
--   Pf: k Text nonneg
-- statement:
--   The Pf construction uses the k Text nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/TheoremIOfIntermediateBounds.lean#L14-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/TheoremIOfIntermediateBounds.lean#L14-L26

import Definitions.hex_e4.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoLowerBoundLargeConductor
import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_e9.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TheoremIOfIntermediateBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
open Classical

theorem Formalism.MainNotions.flipOneThree.Pf.kText_nonneg (X : Dat) (K : Cst) (R : RS X.p X.n') (hb : 0 < X.b') (aa bb : X.TT → ℤ) :
    0 ≤ X.kText K R aa bb := by sorry
