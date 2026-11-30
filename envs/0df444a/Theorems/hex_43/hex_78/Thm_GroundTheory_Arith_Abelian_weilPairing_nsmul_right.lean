-- Prove2me | Theorems.hex_43.hex_78.Thm_GroundTheory_Arith_Abelian_weilPairing_nsmul_right
-- name    : GroundTheory.Arith.Abelian.weilPairing_nsmul_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:07:46.946709+00:00
-- url     : https://prove2.me/theorems/4378fd0e-7236-5a5f-988c-1c84aca537c7
-- title:
--   Abelian: weil Pairing nsmul right
-- statement:
--   The Abelian construction uses the weil Pairing nsmul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilPairingTate.lean#L18-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilPairingTate.lean#L18-L29

import Mathlib
import Definitions.hex_e5.hex_c1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairing
import Definitions.hex_41.hex_ba.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilGaloisFunctionField
import Definitions.hex_b7.hex_9a.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_TateDeterminant
import Definitions.hex_a6.hex_7b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairingTate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve
universe u
variable {F : Type u} [Field F] [DecidableEq F] [IsAlgClosed F] {W : WeierstrassCurve F}
  [W.IsElliptic]

theorem GroundTheory.Arith.Abelian.weilPairing_nsmul_right {n : ℕ} (hn : (n : F) ≠ 0) {S T : W.toAffine.Point}
    (hS : n • S = 0) (hT : n • T = 0) (m : ℕ) :
    weilPairing W n S (m • T) = weilPairing W n S T ^ m := by sorry
