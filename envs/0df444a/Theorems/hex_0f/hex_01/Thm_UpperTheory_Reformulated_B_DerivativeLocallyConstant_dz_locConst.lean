-- Prove2me | Theorems.hex_0f.hex_01.Thm_UpperTheory_Reformulated_B_DerivativeLocallyConstant_dz_locConst
-- name    : UpperTheory.Reformulated.B.DerivativeLocallyConstant.dz_locConst
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:25:14.231331+00:00
-- url     : https://prove2.me/theorems/0f013053-b71e-447f-aca2-dd75ee93074b
-- title:
--   Derivative Locally Constant: dz loc Const
-- statement:
--   The Derivative Locally Constant construction uses the dz loc Const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/DerivativeLocallyConstant.lean#L3-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/DerivativeLocallyConstant.lean#L3-L16

import Mathlib
import Definitions.hex_6b.hex_c6.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DerivativeLocallyConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.DerivativeLocallyConstant.dz_locConst :
    ∀ {Γ A : Type} [inst : Group Γ] [inst_1 : TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [inst_3 : Group A] (ψ : Γ →* A), IsOpen (↑ψ.ker : Set Γ) → IsLocallyConstant (⇑ψ : Γ → A) := by sorry
