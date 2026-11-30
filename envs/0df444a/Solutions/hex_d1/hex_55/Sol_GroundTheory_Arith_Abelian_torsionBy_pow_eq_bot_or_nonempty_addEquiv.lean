-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.torsionBy_pow_eq_bot_or_nonempty_addEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:34:06.449132+00:00
-- url     : https://prove2.me/submissions/4242c249-52b5-4e80-9dd2-2dddef5bbc94

import Mathlib
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_e3.hex_af.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Supersingular
import Theorems.hex_f9.hex_b6.Thm_GroundTheory_Arith_Abelian_IsSupersingular_torsionBy_pow_eq_bot
import Theorems.hex_5a.hex_a6.Thm_GroundTheory_Arith_Abelian_IsOrdinary_nonempty_torsionBy_pow_addEquiv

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
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (r : ℕ) :
    AddSubgroup.torsionBy E.toAffine.Point ((p ^ r : ℕ) : ℤ) = ⊥ ∨
      Nonempty (AddSubgroup.torsionBy E.toAffine.Point ((p ^ r : ℕ) : ℤ) ≃+ ZMod (p ^ r)) := by
  by_cases h : IsSupersingular E p
  · exact Or.inl (h.torsionBy_pow_eq_bot E p r)
  · exact Or.inr (IsOrdinary.nonempty_torsionBy_pow_addEquiv E p h r)
end GroundTheory.Arith.Abelian
