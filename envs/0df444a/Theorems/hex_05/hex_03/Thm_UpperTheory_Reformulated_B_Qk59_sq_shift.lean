-- Prove2me | Theorems.hex_05.hex_03.Thm_UpperTheory_Reformulated_B_Qk59_sq_shift
-- name    : UpperTheory.Reformulated.B.Qk59.sq_shift
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:26:01.340775+00:00
-- url     : https://prove2.me/theorems/05035895-7c35-4071-8d13-3603f515ae62
-- title:
--   Qk59: sq shift
-- statement:
--   The Qk59 construction uses the sq shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SqShift.lean#L3-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SqShift.lean#L3-L25

import Mathlib
import Definitions.hex_7d.hex_be.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SqShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qk59.sq_shift :
    ∀ {G : Type} [inst : Group G]
    [inst_1 : TopologicalSpace G] [IsTopologicalGroup G] [inst_3 : MeasurableSpace G] [BorelSpace G]
    {μ : MeasureTheory.Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {Γ : Subgroup G} [Countable ↥Γ] {D : Set G},
    MeasureTheory.IsFundamentalDomain (↥Γ) D μ →
      ∀ {f : G → ℝ},
        (∀ γ ∈ Γ, ∀ (y : G), f (γ * y) = f y) → ∀ (g : G), ∫ (y : G) in D, f (y * g) ∂μ = ∫ (y : G) in D, f y ∂μ := by sorry
