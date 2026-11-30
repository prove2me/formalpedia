-- Prove2me | Theorems.hex_27.hex_7a.Thm_GroundTheory_Arith_Abelian_Isogeny_ramIdx_eq_insepDeg
-- name    : GroundTheory.Arith.Abelian.Isogeny.ramIdx_eq_insepDeg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:04:54.612664+00:00
-- url     : https://prove2.me/theorems/277a86da-d052-4140-8ecd-3fc790cd2e40
-- title:
--   Isogeny: ram Idx eq insep Deg
-- statement:
--   The Isogeny construction uses the ram Idx eq insep Deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/IsogenyRamification.lean#L289-L326
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/IsogenyRamification.lean#L289-L326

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
open GroundTheory.Arith.Abelian.Isogeny

theorem GroundTheory.Arith.Abelian.Isogeny.ramIdx_eq_insepDeg (φ : Isogeny E E') : φ.ramIdx = φ.insepDeg := by sorry
