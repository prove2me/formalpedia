-- Prove2me | Theorems.hex_06.hex_34.Thm_LateralTheory_E_TwGenNZACPf_lin_rel
-- name    : LateralTheory.E.TwGenNZACPf.lin_rel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:30:03.991765+00:00
-- url     : https://prove2.me/theorems/063403f0-b94b-5cc9-b3cc-177a6ca8fb84
-- title:
--   Tw Gen NZACPf: lin rel
-- statement:
--   The Tw Gen NZACPf construction uses the lin rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TwGenNZACPf.lean#L66-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TwGenNZACPf.lean#L66-L72

import Definitions.hex_88.hex_4c.Def_Development_EtaleCohomology_EtaleSheaves_LCBijPf
import Definitions.hex_f5.hex_a3.Def_Development_EtaleCohomology_EtaleSheaves_TwGenNZACPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E1Cut LateralTheory.E.LocallyConstantH0
open LateralTheory LateralTheory.E LateralTheory.E.TwGenNZACPf
variable {q : ℕ} [NeZero q] {L : Type} [Field L]

theorem LateralTheory.E.TwGenNZACPf.lin_rel (i : ℤ) (z : Prim q L) : twRel q i L ≤ LinearMap.ker (lin i z.1) := by sorry
