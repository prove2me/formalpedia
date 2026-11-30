-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.IsSupersingular.torsionBy_pow_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:09:32.738575+00:00
-- url     : https://prove2.me/submissions/57ae012c-f6ac-4961-809d-3f8125df2278

import Mathlib
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_e3.hex_af.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Supersingular
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some



set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] (E : WeierstrassCurve F)
  [E.IsElliptic] (p : ℕ) [hp : Fact p.Prime] [CharP F p]
omit [IsAlgClosed F] [E.IsElliptic] hp [CharP F p]
namespace GroundTheory.Arith.Abelian
namespace IsSupersingular
theorem _root_.solution (h : IsSupersingular E p) (r : ℕ) :
    AddSubgroup.torsionBy E.toAffine.Point ((p ^ r : ℕ) : ℤ) = ⊥ := by
  have key : ∀ (r : ℕ) (P : E.toAffine.Point), p ^ r • P = 0 → P = 0 := by
    intro r
    induction r with
    | zero => intro P hP; simpa using hP
    | succ r ih =>
      intro P hP
      exact h P (ih (p • P) (by rw [smul_smul, ← pow_succ]; exact hP))
  rw [eq_bot_iff]
  intro P hP
  exact (AddSubgroup.mem_bot).mpr (key r P ((mem_torsionBy_natCast_iff E _ P).mp hP))
end IsSupersingular
end GroundTheory.Arith.Abelian
