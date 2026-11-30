-- Prove2me | Theorems.hex_39.hex_53.Thm_GroundTheory_Arith_Abelian_IsOrdinary_exists_addOrderOf_eq
-- name    : GroundTheory.Arith.Abelian.IsOrdinary.exists_addOrderOf_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:03:40.140428+00:00
-- url     : https://prove2.me/theorems/3953bd89-a3a1-557a-a156-a7553d105fb5
-- title:
--   Is Ordinary: exists add Order Of eq
-- statement:
--   The Is Ordinary construction uses the exists add Order Of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/Supersingular.lean#L171-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/Supersingular.lean#L171-L183

import Mathlib
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_e3.hex_af.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Supersingular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] (E : WeierstrassCurve F)
  [E.IsElliptic] (p : ℕ) [hp : Fact p.Prime] [CharP F p]
omit [CharP F p]

theorem GroundTheory.Arith.Abelian.IsOrdinary.exists_addOrderOf_eq (h : IsOrdinary E p) (r : ℕ) :
    ∃ Q : E.toAffine.Point, p ^ r • Q = 0 ∧ addOrderOf Q = p ^ r := by sorry
