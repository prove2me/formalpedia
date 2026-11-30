-- Prove2me | Theorems.hex_27.hex_22.Thm_GroundTheory_Arith_Abelian_card_torsionBy_prime_eq_one_or_eq
-- name    : GroundTheory.Arith.Abelian.card_torsionBy_prime_eq_one_or_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:03:19.890333+00:00
-- url     : https://prove2.me/theorems/2722d53c-6ce9-5e7d-b2f4-c244c6051a37
-- title:
--   Abelian: card torsion By prime eq one or eq
-- statement:
--   The Abelian construction uses the card torsion By prime eq one or eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/Supersingular.lean#L51-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/Supersingular.lean#L51-L67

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

theorem GroundTheory.Arith.Abelian.card_torsionBy_prime_eq_one_or_eq :
    Nat.card (AddSubgroup.torsionBy E.toAffine.Point (p : ℤ)) = 1 ∨
      Nat.card (AddSubgroup.torsionBy E.toAffine.Point (p : ℤ)) = p := by sorry
