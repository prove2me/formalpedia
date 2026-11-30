-- Prove2me | Theorems.hex_0a.hex_50.Thm_Formalism_MainNotions_flipOneThree_Pf_theorem_I_of_intermediate_bounds
-- name    : Formalism.MainNotions.flipOneThree.Pf.theorem_I_of_intermediate_bounds
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:05:17.291725+00:00
-- url     : https://prove2.me/theorems/0a5004de-74bd-51ab-a940-885efa79e8a1
-- title:
--   Pf: theorem I of intermediate bounds
-- statement:
--   The Pf construction uses the theorem I of intermediate bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/TheoremIOfIntermediateBounds.lean#L28-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/TheoremIOfIntermediateBounds.lean#L28-L77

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

theorem Formalism.MainNotions.flipOneThree.Pf.theorem_I_of_intermediate_bounds (D : Formalism.BasicNotions.D7) (FM : Cst → Dat → Prop) (hR : LPRingIndep) (hLP : ∀ K C, MidLP K C)
    (hMean : ∀ K : Cst, K.Pos → MidMean D K (FM K)) (hN1 : ∀ K : Cst, K.Pos → TransportedAlt K (FactsLP K))
    (hN2 : ∀ K : Cst, K.Pos → TransportedAlt K (fun _ => FM K)) : SecondPartClosed D := by sorry
