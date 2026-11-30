-- Prove2me | Theorems.hex_03.hex_5e.Thm_LateralTheory_E_LeafTw0LocGenPfA_pow_q_eq_one
-- name    : LateralTheory.E.LeafTw0LocGenPfA.pow_q_eq_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T22:37:40.924768+00:00
-- url     : https://prove2.me/theorems/035e76ff-7a51-51bd-9f25-6e56144a3135
-- title:
--   Leaf Tw0 Loc Gen Pf A: pow q eq one
-- statement:
--   The Leaf Tw0 Loc Gen Pf A construction uses the pow q eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PowQEqOne.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PowQEqOne.lean#L8-L13

import Definitions.hex_d8.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_LeafTw0LocSplitOf
import Definitions.hex_b5.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_PowQEqOne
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafTw0LocGenPfA

theorem LateralTheory.E.LeafTw0LocGenPfA.pow_q_eq_one {q : ℕ} {B : Type} [CommRing B] (x : B)
    (hx : Polynomial.aeval x (Polynomial.cyclotomic q ℤ) = 0) : x ^ q = 1 := by sorry
