-- Prove2me | Theorems.hex_47.hex_4d.Thm_GroundTheory_Arith_Abelian_isSupersingular_iff_torsionBy_eq_bot
-- name    : GroundTheory.Arith.Abelian.isSupersingular_iff_torsionBy_eq_bot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:03:24.12018+00:00
-- url     : https://prove2.me/theorems/474de38c-ba7b-5704-8d9a-71d190a3c599
-- title:
--   Abelian: is Supersingular iff torsion By eq bot
-- statement:
--   The Abelian construction uses the is Supersingular iff torsion By eq bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/Supersingular.lean#L70-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/Supersingular.lean#L70-L80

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
omit [IsAlgClosed F] [E.IsElliptic] hp [CharP F p]

theorem GroundTheory.Arith.Abelian.isSupersingular_iff_torsionBy_eq_bot :
    IsSupersingular E p ↔ AddSubgroup.torsionBy E.toAffine.Point (p : ℤ) = ⊥ := by sorry
