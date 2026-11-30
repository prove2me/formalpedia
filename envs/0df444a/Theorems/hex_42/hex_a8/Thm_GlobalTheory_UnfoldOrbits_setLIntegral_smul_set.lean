-- Prove2me | Theorems.hex_42.hex_a8.Thm_GlobalTheory_UnfoldOrbits_setLIntegral_smul_set
-- name    : GlobalTheory.UnfoldOrbits.setLIntegral_smul_set
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:50:16.347796+00:00
-- url     : https://prove2.me/theorems/42a8e3c4-6e77-5c16-8b88-214dbd219fbf
-- title:
--   Unfold Orbits: set LIntegral smul set
-- statement:
--   The Unfold Orbits construction uses the set LIntegral smul set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldIntegralFundamentalDomain.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldIntegralFundamentalDomain.lean#L14-L18

import Mathlib
import Definitions.hex_c0.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldIntegralFundamentalDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Pointwise
open GlobalTheory GlobalTheory.UnfoldOrbits
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]

theorem GlobalTheory.UnfoldOrbits.setLIntegral_smul_set (μ : Measure G) [μ.IsMulLeftInvariant] (a : G) (s : Set G) (h : G → ENNReal) :
    ∫⁻ x in a • s, h x ∂μ = ∫⁻ x in s, h (a * x) ∂μ := by sorry
