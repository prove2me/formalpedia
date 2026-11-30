-- Prove2me | solution 1 for GlobalTheory.Spread.lbIso_pow_pull_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:29:47.858828+00:00
-- url     : https://prove2.me/submissions/54a589d8-cd30-4581-8962-3de5bd16f096

import Mathlib
import Definitions.hex_32.hex_e8.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_FiniteDimensionalBase
import Definitions.hex_bf.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsIsHomFamilyComplex
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MorphismsSpreadOutToFgSubalgebra
import Definitions.hex_bc.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_NonemptyIsLimitBaseChange
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_c3.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsFgForallOverLbIso
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
import Theorems.hex_4b.hex_75.Thm_GlobalTheory_lbIso_lbPow
import Theorems.hex_97.hex_b0.Thm_GlobalTheory_lbIso_lbPow_pull
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory
open GlobalTheory.Spread
variable {W X X' Y Z : Scheme.{0}}
namespace GlobalTheory.Spread
theorem _root_.solution {L : LB X} {L' : LB X'} (hL : L.IsLB) (hL' : L'.IsLB) {F : X' ⟶ X}
    (h : LBIso L' (L.pull F)) (g : Y ⟶ X') {a : Y ⟶ X} (ha : a = g ≫ F) (N : ℕ) :
    LBIso (lbPow (L'.pull g) N) ((lbPow L N).pull a) :=
  LBIso.trans (isLB_lbPow (pull_isLB hL' _) _) (isLB_lbPow (pull_isLB hL _) _) (pull_isLB (isLB_lbPow hL _) _)
    (lbIso_lbPow (LBIso.chartPull (chartPullPull L' g) (chartPullSame L _ _ _ g fun _ => ha) h) N)
    (lbIso_lbPow_pull hL a N)
end GlobalTheory.Spread
