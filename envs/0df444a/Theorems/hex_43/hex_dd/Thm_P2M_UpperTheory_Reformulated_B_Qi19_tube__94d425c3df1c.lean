-- Prove2me | Theorems.hex_43.hex_dd.Thm_P2M_UpperTheory_Reformulated_B_Qi19_tube__94d425c3df1c
-- name    : P2M_UpperTheory_Reformulated_B_Qi19_tube__94d425c3df1c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:54:14.622624+00:00
-- url     : https://prove2.me/theorems/43ddbd1c-1014-5979-8e63-840e58ec9785
-- title:
--   P2 M Upper Theory Reformulated B Qi19 tube  94d425c3df1c: P2 M Upper Theory Reformulated B Qi19 tube  94d425c3df1c
-- statement:
--   The P2 M Upper Theory Reformulated B Qi19 tube  94d425c3df1c construction uses the P2 M Upper Theory Reformulated B Qi19 tube  94d425c3df1c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/Tube.lean#L3-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/Tube.lean#L3-L31

import Mathlib
import Definitions.hex_e1.hex_93.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Tube
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_Qi19_tube__94d425c3df1c.{u_1, u_2} :
    ∀ {G : Type u_1} {X : Type u_2} [inst : Group G] [inst_1 : TopologicalSpace G] [ContinuousInv G]
    [inst_3 : TopologicalSpace X] (T : G → X → X),
    (Continuous fun (p : G × X) ↦ T p.1 p.2) →
      (∀ (w : X), T (1 : G) w = w) →
        (∀ (k : G) (w : X), T k⁻¹ (T k w) = w) →
          ∀ {g : X → ℂ},
            IsLocallyConstant g → HasCompactSupport g → ∀ᶠ (k : G) in nhds (1 : G), ∀ (w : X), g (T k w) = g w := by sorry

alias «UpperTheory».«Reformulated».«B».«Qi19».«tube».«» := P2M_UpperTheory_Reformulated_B_Qi19_tube__94d425c3df1c
