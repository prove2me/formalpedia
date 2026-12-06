-- Prove2me | Theorems.hex_16.hex_99.Thm_P2M_GlobalTheory_CompanionTheory_MPDict_IsomT_cg__cca86dcdcbdc
-- name    : P2M_GlobalTheory_CompanionTheory_MPDict_IsomT_cg__cca86dcdcbdc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:55:56.334903+00:00
-- url     : https://prove2.me/theorems/16992b89-fc51-5574-b22e-72f6bfc249fd
-- title:
--   P2 M Global Theory Companion Theory MPDict Isom T cg  cca86dcdcbdc: P2 M Global Theory Companion Theory MPDict Isom T cg  cca86dcdcbdc
-- statement:
--   The P2 M Global Theory Companion Theory MPDict Isom T cg  cca86dcdcbdc construction uses the P2 M Global Theory Companion Theory MPDict Isom T cg  cca86dcdcbdc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermRepOfIsometric.lean#L68-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermRepOfIsometric.lean#L68-L72

import Mathlib
import Definitions.hex_40.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPullHermPullLine
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_53.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedA
import Definitions.hex_11.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Birational
import Definitions.hex_53.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_IsSmoothHermConstLine
import Definitions.hex_3a.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermRepOfIsometric
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068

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
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open GlobalTheory.ArithmeticHeightTower GlobalTheory.CompanionTheory.MPDict
open GlobalTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MPDict.IsomT
variable {X : Scheme.{0}}

theorem P2M_GlobalTheory_CompanionTheory_MPDict_IsomT_cg__cca86dcdcbdc {G : Type*} [CommGroup G] {x y g p q : G} (h : x * g = y) (h' : q = g * p) :
    x⁻¹ * p = y⁻¹ * q := by sorry

alias «GlobalTheory».«CompanionTheory».«MPDict».«IsomT».«cg₁» := P2M_GlobalTheory_CompanionTheory_MPDict_IsomT_cg__cca86dcdcbdc
