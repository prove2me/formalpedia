-- Prove2me | Theorems.hex_20.hex_15.Thm_LateralTheory_E_FibStalkPf_eqv_right
-- name    : LateralTheory.E.FibStalkPf.eqv_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:58:53.754997+00:00
-- url     : https://prove2.me/theorems/2015a5f0-ad50-5fe9-b0e1-d798fa7ba9da
-- title:
--   Fib Stalk Pf: eqv right
-- statement:
--   The Fib Stalk Pf construction uses the eqv right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FibStalkPf.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FibStalkPf.lean#L28-L34

import Definitions.hex_55.hex_b3.Def_Development_EtaleCohomology_EtaleSheaves_FibClosedPf
import Definitions.hex_0a.hex_b3.Def_Development_EtaleCohomology_EtaleSheaves_FibStalkPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.FibPf LateralTheory.E.FibClosedPf
open LateralTheory LateralTheory.E LateralTheory.E.FibStalkPf

theorem LateralTheory.E.FibStalkPf.eqv_right {q : ℕ} {E E' E'' : Spc} {f : E ⟶ E'} {g : E' ⟶ E''} {F : Shv (ZMod q)} (h : Eqv _ (f ≫ g) F) (hf : Eqv _ f F) :
    Eqv _ g F := by sorry
