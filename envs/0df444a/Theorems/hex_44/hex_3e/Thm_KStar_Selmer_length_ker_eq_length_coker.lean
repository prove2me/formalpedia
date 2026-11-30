-- Prove2me | Theorems.hex_44.hex_3e.Thm_KStar_Selmer_length_ker_eq_length_coker
-- name    : KStar.Selmer.length_ker_eq_length_coker
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:11:27.318679+00:00
-- url     : https://prove2.me/theorems/443e79d4-a5bf-48c1-84e3-b0c1e778e97d
-- title:
--   Selmer: length ker eq length coker
-- statement:
--   The Selmer construction uses the length ker eq length coker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/SelmerDuality/LengthExact.lean#L39-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/SelmerDuality/LengthExact.lean#L39-L45

import Definitions.hex_7f.hex_cc.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_H1cEqH1
import Definitions.hex_a5.hex_0b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_LengthExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Selmer
open Matrix Module
variable {R : Type*} [Ring R] {A B C D : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B]
  [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]

theorem KStar.Selmer.length_ker_eq_length_coker (f : A →ₗ[R] A) (hfin : Module.length R A ≠ ⊤) :
    Module.length R (LinearMap.ker f) = Module.length R (A ⧸ LinearMap.range f) := by sorry
