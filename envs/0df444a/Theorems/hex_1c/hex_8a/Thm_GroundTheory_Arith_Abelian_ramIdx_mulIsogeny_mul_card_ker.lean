-- Prove2me | Theorems.hex_1c.hex_8a.Thm_GroundTheory_Arith_Abelian_ramIdx_mulIsogeny_mul_card_ker
-- name    : GroundTheory.Arith.Abelian.ramIdx_mulIsogeny_mul_card_ker
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:03:34.799808+00:00
-- url     : https://prove2.me/theorems/1c8a9121-1078-5810-b767-7c51afd70e0c
-- title:
--   Abelian: ram Idx mul Isogeny mul card ker
-- statement:
--   The Abelian construction uses the ram Idx mul Isogeny mul card ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/IsogenyRamification.lean#L81-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/IsogenyRamification.lean#L81-L168

import Mathlib
import Definitions.hex_07.hex_38.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyValuation
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_e5.hex_c1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairing
import Definitions.hex_af.hex_aa.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyRamification
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
  IsDedekindDomain WithZero IntermediateField
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] {E E' E'' : WeierstrassCurve F}
  [E.IsElliptic] [E'.IsElliptic] [E''.IsElliptic]
variable (E)

theorem GroundTheory.Arith.Abelian.ramIdx_mulIsogeny_mul_card_ker (n : ℤ) (hn : n ≠ 0) :
    (mulIsogeny E n hn).ramIdx * Nat.card (mulIsogeny E n hn).pointHom.ker = n.natAbs ^ 2 := by sorry
