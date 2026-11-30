-- Prove2me | Theorems.hex_36.hex_90.Thm_UpperTheory_ConvolutionTheory_Loc_sbInv
-- name    : UpperTheory.ConvolutionTheory.Loc.sbInv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:23:20.946023+00:00
-- url     : https://prove2.me/theorems/369002ef-309f-5cf5-bfe5-9da720e1155b
-- title:
--   Loc: sb Inv
-- statement:
--   The Loc construction uses the sb Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/SbInv.lean#L5-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/SbInv.lean#L5-L40

import Definitions.hex_96.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweSpace
import Definitions.hex_ff.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_SbInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SplitWeil

theorem UpperTheory.ConvolutionTheory.Loc.sbInv :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G], ∀ φ ∈ SB G, ∀ K : Subgroup G, IsOpen (K : Set G) → IsCompact (K : Set G) → TotallyDisconnectedSpace G →
      ∃ U : Subgroup G, IsOpen (U : Set G) ∧ U ≤ K ∧ ∀ u ∈ U, ∀ g, φ (u * g) = φ g ∧ φ (g * u) = φ g := by sorry
