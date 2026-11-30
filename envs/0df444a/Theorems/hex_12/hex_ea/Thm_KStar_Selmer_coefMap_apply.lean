-- Prove2me | Theorems.hex_12.hex_ea.Thm_KStar_Selmer_coefMap_apply
-- name    : KStar.Selmer.coefMap_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:56:55.991549+00:00
-- url     : https://prove2.me/theorems/12ea621f-a96e-4fa7-bd75-06610e0abae6
-- title:
--   Selmer: coef Map apply
-- statement:
--   The Selmer construction uses the coef Map apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/SelmerDuality/H1cEqH1.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/SelmerDuality/H1cEqH1.lean#L44-L46

import Mathlib
import Definitions.hex_7f.hex_cc.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_H1cEqH1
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
variable {R : Type*} [CommRing R] {m n m' n' : Type*}

theorem KStar.Selmer.coefMap_apply [Fintype n] (Φ : Matrix m n R) (M : Type*) [AddCommGroup M] [Module R M]
    (v : n → M) (i : m) : coefMap Φ M v i = ∑ j, Φ i j • v j := by sorry
