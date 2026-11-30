-- Prove2me | solution 1 for PositivityTheory.Xgn.TestGroupPoint.cubN_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:35:55.090518+00:00
-- url     : https://prove2.me/submissions/5e6f6060-cba1-4214-8602-b8b3a384a394

import Mathlib
import Definitions.hex_72.hex_1c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_WeilfunCore
import Definitions.hex_24.hex_ad.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CubNMulOfPow
import Theorems.hex_6c.hex_8a.Thm_PositivityTheory_Xgn_TestGroupPoint_cubN_add
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace PositivityTheory.Xgn.TestGroupPoint
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor PositivityTheory.HtPt.Weilfun
section Alg
variable {A U : Type} [CommGroup A] [CommGroup U] {θ : A → A → A → U}
private theorem cubN_succ_chow_mahler_families (k : ℕ) (a m x : A) :
    cubN θ (k + 1) a m x = cubN θ k a m x * θ (a * m ^ k) m x := by
  simp only [cubN, Finset.prod_range_succ]
end Alg
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {L : RigLB G}
end PositivityTheory.Xgn.TestGroupPoint
end
end

set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor PositivityTheory.HtPt.Weilfun
variable {A U : Type} [CommGroup A] [CommGroup U] {θ : A → A → A → U}
namespace PositivityTheory.Xgn.TestGroupPoint
theorem _root_.solution (h : IsCub θ) (N M : ℕ) (y x : A) :
    cubN θ (N * M) 1 y x = cubN θ N 1 (y ^ M) x * cubN θ M 1 y x ^ N := by
  induction N with
  | zero => simp [cubN]
  | succ N ih =>
    rw [Nat.succ_mul, cubN_add h (N * M) M y x, ih, cubN_succ_chow_mahler_families N, pow_succ (cubN θ M 1 y x) N,
      _root_.one_mul, show (y ^ M) ^ N = y ^ (N * M) by rw [← pow_mul, mul_comm]]
    ac_rfl
end PositivityTheory.Xgn.TestGroupPoint
