-- Prove2me | solution 1 for GlobalTheory.LamCalc.lbIso_cubeLB_mul_right_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:38:30.471224+00:00
-- url     : https://prove2.me/submissions/0696a8a3-ef47-4f64-a7c2-562abc09c53b

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_07.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LbIsoCubeLBMulRightOf
import Theorems.hex_cb.hex_a9.Thm_GlobalTheory_LamCalc_lbIso_sum
import Theorems.hex_7e.hex_ff.Thm_GlobalTheory_LamCalc_cubeLB_isLB
import Theorems.hex_f6.hex_ad.Thm_GlobalTheory_LamCalc_lbIso_cubeLB_mul_right
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.LamCalc
open GlobalTheory.PrimNorm
variable {S : Scheme.{0}} {A B : Over S} [GrpObj A] [IsCommMonObj A] [GrpObj B] [IsCommMonObj B]
  {L : LB A.left} {M : LB B.left} {T : Over S}
namespace GlobalTheory.LamCalc
theorem _root_.solution (hL : L.IsLB) (hM : M.IsLB) (hT : ∃ t : LB.Gen (Theta A L), t.IsGen)
    (hT' : ∃ t : LB.Gen (Theta B M), t.IsGen) {x y y' : T ⟶ A} {u v v' : T ⟶ B}
    (h : LBIso (cubeLB A ![x, y] L) (cubeLB B ![u, v] M)) (h' : LBIso (cubeLB A ![x, y'] L) (cubeLB B ![u, v'] M)) :
    LBIso (cubeLB A ![x, y * y'] L) (cubeLB B ![u, v * v'] M) :=
  have a : (cubeProd L x y x y').IsLB := DVR.linComb_isLB _ hL _ _
  have b : (cubeProd M u v u v').IsLB := DVR.linComb_isLB _ hM _ _
  LBIso.trans (cubeLB_isLB hL _) a (cubeLB_isLB hM _) (lbIso_cubeLB_mul_right hL hT x y y')
    (LBIso.trans a b (cubeLB_isLB hM _) (lbIso_sum h h') (lbIso_cubeLB_mul_right hM hT' u v v').symm)
end GlobalTheory.LamCalc
