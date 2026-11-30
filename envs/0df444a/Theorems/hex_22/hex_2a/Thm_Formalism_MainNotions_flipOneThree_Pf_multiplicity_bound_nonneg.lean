-- Prove2me | Theorems.hex_22.hex_2a.Thm_Formalism_MainNotions_flipOneThree_Pf_multiplicity_bound_nonneg
-- name    : Formalism.MainNotions.flipOneThree.Pf.multiplicity_bound_nonneg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:02:58.51414+00:00
-- url     : https://prove2.me/theorems/222a0e54-1346-50b3-9996-82e990defacc
-- title:
--   Pf: multiplicity bound nonneg
-- statement:
--   The Pf construction uses the multiplicity bound nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/ThresholdFixedWeightFacts.lean#L168-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/ThresholdFixedWeightFacts.lean#L168-L171

import Definitions.hex_e1.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TwoHundredLeRadius
import Definitions.hex_3b.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorizationBoundMonoLattices
import Definitions.hex_a9.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LocalHypothesisOfGlobal
import Definitions.hex_6d.hex_f9.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ThresholdFixedWeightFacts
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

theorem Formalism.MainNotions.flipOneThree.Pf.multiplicity_bound_nonneg (K : Cst) (hK : K.Pos) (X : Dat) : 0 ≤ m0I K.Cm X.p X.m X.G' X.N₁ X.c4 := by sorry
