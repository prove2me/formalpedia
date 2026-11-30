-- Prove2me | Theorems.hex_1a.hex_0b.Thm_LateralTheory_E_E8_TwSec_FieldZ_pow_val
-- name    : LateralTheory.E.E8.TwSec.FieldZ.pow_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:54:14.644171+00:00
-- url     : https://prove2.me/theorems/1a0b3806-adcf-5fd1-9673-cb4822bde4c9
-- title:
--   Field Z: pow val
-- statement:
--   The Field Z construction uses the pow val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwFieldZPf.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwFieldZPf.lean#L18-L20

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

theorem LateralTheory.E.E8.TwSec.FieldZ.pow_val (ζ : Prim q K) (n : ℕ) : ζ.1 ^ n = ζ.1 ^ ((n : ZMod q).val) := by sorry
