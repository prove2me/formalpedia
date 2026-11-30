-- Prove2me | Theorems.hex_15.hex_26.Thm_Formalism_MainNotions_flipOneThree_Pf_kF_nonneg
-- name    : Formalism.MainNotions.flipOneThree.Pf.kF_nonneg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:00:41.495477+00:00
-- url     : https://prove2.me/theorems/1526e91c-68d8-5a22-a964-b26c2195c3bf
-- title:
--   Pf: k F nonneg
-- statement:
--   The Pf construction uses the k F nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/TheoremIOfIntermediateBounds.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/TheoremIOfIntermediateBounds.lean#L10-L11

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

theorem Formalism.MainNotions.flipOneThree.Pf.kF_nonneg (X : Dat) (K : Cst) (R : RS X.p X.n') (al be : X.TT → ℕ) : 0 ≤ X.kF K R al be := by sorry
