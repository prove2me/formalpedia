-- Prove2me | Theorems.hex_12.hex_6b.Thm_P2M_UpperTheory_Reformulated_B_MulLinearAe_mulL_ae__17d8de185710
-- name    : P2M_UpperTheory_Reformulated_B_MulLinearAe_mulL_ae__17d8de185710
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T23:46:13.081475+00:00
-- url     : https://prove2.me/theorems/126b9519-e9c7-51f9-9080-53503f5834d8
-- title:
--   P2 M Upper Theory Reformulated B Mul Linear Ae mul L ae  17d8de185710: P2 M Upper Theory Reformulated B Mul Linear Ae mul L ae  17d8de185710
-- statement:
--   The P2 M Upper Theory Reformulated B Mul Linear Ae mul L ae  17d8de185710 construction uses the P2 M Upper Theory Reformulated B Mul Linear Ae mul L ae  17d8de185710 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/MulLinearAe.lean#L5-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/MulLinearAe.lean#L5-L21

import Mathlib
import Definitions.hex_66.hex_35.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MultiplicationFunction
import Definitions.hex_28.hex_93.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MultiplicationNormBound
import Definitions.hex_1b.hex_70.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MulLinearAe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_MulLinearAe_mulL_ae__17d8de185710.{u_1} :
    ∀ {X : Type u_1} [inst : MeasurableSpace X] {ν : MeasureTheory.Measure X} (c : X → ℝ) (hc : Measurable c)
      (hb : ∀ (x : X), |c x| ≤ (1 : ℝ)) (f : ↥(MeasureTheory.Lp ℂ (2 : ENNReal) ν)),
      (↑(↑((UpperTheory.Reformulated.B.MultiplicationNormBound.mulL c hc hb : ↥(MeasureTheory.Lp ℂ (2 : ENNReal) ν) → ↥(MeasureTheory.Lp ℂ (2 : ENNReal) ν))
                        f) :
              X →ₘ[ν] ℂ) :
          X → ℂ) =ᵐ[ν]
        fun (x : X) ↦ (↑(c x) : ℂ) * (↑(↑f : X →ₘ[ν] ℂ) : X → ℂ) x := by sorry

alias «UpperTheory».«Reformulated».«B».«MulLinearAe».«mulL_ae».«» := P2M_UpperTheory_Reformulated_B_MulLinearAe_mulL_ae__17d8de185710
