-- Prove2me | Theorems.hex_2c.hex_51.Thm_UpperTheory_Reformulated_B_Qf19_exists_canon
-- name    : UpperTheory.Reformulated.B.Qf19.exists_canon
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:11:20.000314+00:00
-- url     : https://prove2.me/theorems/2c51c9cd-1de5-538b-821a-b8305ee66564
-- title:
--   Qf19: exists canon
-- statement:
--   The Qf19 construction uses the exists canon property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsEigvec.lean#L67-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsEigvec.lean#L67-L102

import Mathlib
import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_6a.hex_cc.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsEigvec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing Polynomial

theorem UpperTheory.Reformulated.B.Qf19.exists_canon :
    ∀ {R : Type} [inst : CommRing R] [inst_1 : IsLocalRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
      (X : Matrix (Fin (3 : ℕ)) (Fin (3 : ℕ)) R),
      (∀ (a b : Fin (3 : ℕ)), a ≠ b → IsUnit (X a a - X b b)) →
        (∀ (a b : Fin (3 : ℕ)), a ≠ b → X a b ∈ IsLocalRing.maximalIdeal R) →
          ∃ (h : GL (Fin (3 : ℕ)) R), UpperTheory.V.UnitaryThreeInertia.Canon X h := by sorry
