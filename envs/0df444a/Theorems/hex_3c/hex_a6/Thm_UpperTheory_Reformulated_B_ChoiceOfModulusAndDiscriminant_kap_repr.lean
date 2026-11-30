-- Prove2me | Theorems.hex_3c.hex_a6.Thm_UpperTheory_Reformulated_B_ChoiceOfModulusAndDiscriminant_kap_repr
-- name    : UpperTheory.Reformulated.B.ChoiceOfModulusAndDiscriminant.kap_repr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:21:30.699008+00:00
-- url     : https://prove2.me/theorems/3ca61f93-d326-4687-b179-a8f209da00a7
-- title:
--   Choice Of Modulus And Discriminant: kap repr
-- statement:
--   The Choice Of Modulus And Discriminant construction uses the kap repr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ChoiceOfModulusAndDiscriminant.lean#L38-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ChoiceOfModulusAndDiscriminant.lean#L38-L62

import Mathlib
import Definitions.hex_4b.hex_f8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ChoiceOfModulusAndDiscriminant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped IntermediateField TensorProduct Matrix Pointwise NumberField Topology ContDiff NNReal ENNReal Polynomial DirectSum BigOperators InnerProductSpace Manifold

theorem UpperTheory.Reformulated.B.ChoiceOfModulusAndDiscriminant.kap_repr :
    ∀ {a : ℕ} {b c : ℤ} {d : ℕ},
      UpperTheory.Reformulated.B.ChoiceOfModulusAndDiscriminant.CmOK a b c d →
        ∀ {x : ℂ}, x ∈ UpperTheory.Reformulated.B.ChoiceOfModulusAndDiscriminant.KF b d → ∃ (u : ℚ) (v : ℚ), x = (↑u : ℂ) + (↑v : ℂ) * UpperTheory.Reformulated.B.ChoiceOfModulusAndDiscriminant.cmTheta b d := by sorry
