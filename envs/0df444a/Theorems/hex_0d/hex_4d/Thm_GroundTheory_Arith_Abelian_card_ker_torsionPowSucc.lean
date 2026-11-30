-- Prove2me | Theorems.hex_0d.hex_4d.Thm_GroundTheory_Arith_Abelian_card_ker_torsionPowSucc
-- name    : GroundTheory.Arith.Abelian.card_ker_torsionPowSucc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:03:15.658162+00:00
-- url     : https://prove2.me/theorems/0d4d8a8b-e154-59e0-9138-a07216a1cb6d
-- title:
--   Abelian: card ker torsion Pow Succ
-- statement:
--   The Abelian construction uses the card ker torsion Pow Succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/Supersingular.lean#L133-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/Supersingular.lean#L133-L144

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

theorem GroundTheory.Arith.Abelian.card_ker_torsionPowSucc (r : ℕ) :
    Nat.card (torsionPowSucc E p r).ker = Nat.card (AddSubgroup.torsionBy E.toAffine.Point (p : ℤ)) := by sorry
