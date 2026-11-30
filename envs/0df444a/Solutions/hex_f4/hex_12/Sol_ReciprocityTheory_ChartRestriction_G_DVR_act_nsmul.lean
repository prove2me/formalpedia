-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.act_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T07:18:16.912266+00:00
-- url     : https://prove2.me/submissions/09c77c7b-7b87-462f-b191-d534bb5a6439

import Definitions.hex_9e.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullbackValuationInvarianceOf
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {O : Type} [CommRing O] [StarRing O] [Module O D.X]
namespace ReciprocityTheory.ChartRestriction.G.DVR
theorem _root_.solution (oa : D.OAct O) (w : O) (n : ℕ) : oa.onB.act ((n : O) * w) = oa.onB.act w ^ n := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, pow_zero]
    have h := oa.onB.map_add 0 0
    rw [add_zero] at h
    have h2 : oa.onB.act 0 * oa.onB.act 0 = oa.onB.act 0 * 1 := by
      rw [_root_.mul_one]; exact h.symm
    exact _root_.mul_left_cancel h2
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, _root_.one_mul, oa.onB.map_add, ih, pow_succ]
    rfl
end ReciprocityTheory.ChartRestriction.G.DVR
