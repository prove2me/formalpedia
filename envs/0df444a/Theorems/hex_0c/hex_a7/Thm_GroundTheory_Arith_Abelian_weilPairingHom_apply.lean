-- Prove2me | Theorems.hex_0c.hex_a7.Thm_GroundTheory_Arith_Abelian_weilPairingHom_apply
-- name    : GroundTheory.Arith.Abelian.weilPairingHom_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:31:44.099414+00:00
-- url     : https://prove2.me/theorems/0ca76967-9601-5dcb-8507-8b631432cb87
-- title:
--   Abelian: weil Pairing Hom apply
-- statement:
--   The Abelian construction uses the weil Pairing Hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilPairing.lean#L400-L403
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilPairing.lean#L400-L403

import Mathlib
import Definitions.hex_73.hex_ee.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilTranslate
import Definitions.hex_ae.hex_78.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilFixedField
import Definitions.hex_e5.hex_c1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine AddSubgroup
universe u
variable {F : Type u} [Field F] [DecidableEq F] [IsAlgClosed F] (W : WeierstrassCurve F)
  [W.IsElliptic]
local notation "ι" => algebraMap F W.toAffine.FunctionField
variable {W}
variable (W)
variable {W}

theorem GroundTheory.Arith.Abelian.weilPairingHom_apply {n : ℕ} (hn : (n : F) ≠ 0) (S T : torsionBy W.toAffine.Point n) :
    (((Additive.toMul (weilPairingHom hn S T) : rootsOfUnity n F) : Fˣ) : F) =
      weilPairing W n S T := by sorry
