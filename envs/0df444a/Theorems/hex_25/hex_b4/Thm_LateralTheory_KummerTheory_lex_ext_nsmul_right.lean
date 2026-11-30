-- Prove2me | Theorems.hex_25.hex_b4.Thm_LateralTheory_KummerTheory_lex_ext_nsmul_right
-- name    : LateralTheory.KummerTheory.lex_ext_nsmul_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:31:25.37645+00:00
-- url     : https://prove2.me/theorems/25b41468-14ce-59a7-930c-e37f7a72666c
-- title:
--   Kummer Theory: lex ext nsmul right
-- statement:
--   The Kummer Theory construction uses the lex ext nsmul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/LimExtHlPf.lean#L44-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/LimExtHlPf.lean#L44-L48

import Definitions.hex_24.hex_9a.Def_Development_EtaleCohomology_KummerTheory_LimitPf
import Definitions.hex_0e.hex_10.Def_Development_EtaleCohomology_KummerTheory_LimExtHlPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory

theorem LateralTheory.KummerTheory.lex_ext_nsmul_right (q : ℕ) {X Y S : Scheme.{0}} (pX : X ⟶ S) (pY : Y ⟶ S) (a n i : ℤ) (m : ℕ)
    (x : Ht q (sch.obj X) a i) (y : Ht q (sch.obj Y) (n - a) 0) :
    ext q pX pY a n i x (m • y) = m • ext q pX pY a n i x y := by sorry
