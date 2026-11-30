-- Prove2me | Theorems.hex_10.hex_68.Thm_UpperTheory_mirabolic_row_congruence
-- name    : UpperTheory.mirabolic_row_congruence
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:32:54.016377+00:00
-- url     : https://prove2.me/theorems/10683882-4954-44a1-99c4-2f80776c41a9
-- title:
--   Upper Theory: mirabolic row congruence
-- statement:
--   The Upper Theory construction uses the mirabolic row congruence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/MirabolicRowCongruence.lean#L3-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/MirabolicRowCongruence.lean#L3-L18

import Mathlib
import Definitions.hex_15.hex_fa.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MirabolicRowCongruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.mirabolic_row_congruence :
    ∀ {R : Type} [CommRing R] (I J : Ideal R) (g : GL (Fin 2) R), I ≤ J →
        Matrix.vecMul ![0, 1] ((Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I) g : GL (Fin 2) (R ⧸ I)) : Matrix (Fin 2) (Fin 2) (R ⧸ I)) = ![0, 1] →
        Matrix.vecMul ![0, 1] ((Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk J) g : GL (Fin 2) (R ⧸ J)) : Matrix (Fin 2) (Fin 2) (R ⧸ J)) = ![0, 1] := by sorry
