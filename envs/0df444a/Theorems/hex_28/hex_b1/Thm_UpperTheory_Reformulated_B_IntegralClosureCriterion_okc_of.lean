-- Prove2me | Theorems.hex_28.hex_b1.Thm_UpperTheory_Reformulated_B_IntegralClosureCriterion_okc_of
-- name    : UpperTheory.Reformulated.B.IntegralClosureCriterion.okc_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T01:21:45.703899+00:00
-- url     : https://prove2.me/theorems/28b14de5-c987-5f4a-8c4e-b75156e1ce53
-- title:
--   Integral Closure Criterion: okc of
-- statement:
--   The Integral Closure Criterion construction uses the okc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IntegralClosureCriterion.lean#L18-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IntegralClosureCriterion.lean#L18-L33

import Mathlib
import Definitions.hex_05.hex_a0.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_ConjEMemHostFIff
import Definitions.hex_83.hex_4d.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData
import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_d3.hex_78.Def_Formalism_LocalRingCardinality_Params
import Definitions.hex_54.hex_26.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AdjoinSqrtEqRatSpan
import Definitions.hex_b0.hex_ab.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegralQuadraticHalfInt
import Definitions.hex_4b.hex_f8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegralClosureCriterion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.IntegralClosureCriterion.okc_of :
    ∀ (D : Formalism.L2.Ker.Car) (u : NumberField.RingOfIntegers ↥D.host.K),
      UpperTheory.Reformulated.B.IntegralClosureCriterion.OKc D ((D.host.φ₀ : D.host.E → ℂ) (↑(↑u : ↥D.host.K) : D.host.E)) := by sorry
