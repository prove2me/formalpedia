-- Prove2me | Theorems.hex_1d.hex_63.Thm_LateralTheory_E_E8_TwSec_FieldZ_ex_spec
-- name    : LateralTheory.E.E8.TwSec.FieldZ.ex_spec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:54:14.666676+00:00
-- url     : https://prove2.me/theorems/1d638525-c20a-5b9b-891c-3e9776016ad1
-- title:
--   Field Z: ex spec
-- statement:
--   The Field Z construction uses the ex spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwFieldZPf.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwFieldZPf.lean#L36-L40

import Definitions.hex_5d.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwSecKillCut
import Definitions.hex_5a.hex_72.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwFieldZPf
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
open LateralTheory LateralTheory.E LateralTheory.E.E8 LateralTheory.E.E8.TwSec LateralTheory.E.E8.TwSec.FieldZ
variable {q : ℕ} [NeZero q] {K : Type} [CommRing K] [IsDomain K]

theorem LateralTheory.E.E8.TwSec.FieldZ.ex_spec (j : ℤ) (ζ ξ : Prim q K) (u : (ZMod q)ˣ) (h : ξ.1 = ζ.1 ^ (u : ZMod q).val) :
    ex j ζ ξ = ((u ^ j : (ZMod q)ˣ) : ZMod q) := by sorry
