-- Prove2me | solution 1 for PositivityTheory.HtPt.Rf.down_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:40:03.992052+00:00
-- url     : https://prove2.me/submissions/57dfa179-5c74-438d-843f-5aa24f58bdca

import Definitions.hex_3f.hex_b3.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RfTors
import Definitions.hex_b2.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FiniteAlgebraSplitLocal
import Definitions.hex_42.hex_3f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsFinFlatSub
import Definitions.hex_52.hex_a3.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateDatumStatement
import Definitions.hex_ef.hex_e3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartFH
import Definitions.hex_0c.hex_c7.Def_ReciprocityTheory_DualLattices_TowerZeroSurjective
import Definitions.hex_f4.hex_79.Def_ReciprocityTheory_DualLattices_LinPairStatement
import Definitions.hex_ab.hex_00.Def_ReciprocityTheory_DualLattices_LengthDegreeAbelianVariety
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_59.hex_e7.Def_ReciprocityTheory_DualLattices_SubMemOfCompat
import Definitions.hex_11.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_GenericFiberCubeInclusion
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_e3.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSeparatedOfIsQProjOver
import Definitions.hex_b5.hex_41.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_IsEigBasisIff
import Definitions.hex_10.hex_fd.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_IsLocalHomOfFinite
import Theorems.hex_02.hex_7a.Thm_PositivityTheory_HtPt_Rf_down_bij
import Theorems.hex_72.hex_61.Thm_PositivityTheory_HtPt_Rf_down_mul
import Theorems.hex_e2.hex_21.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_id
import Theorems.hex_d3.hex_a8.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_left
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry TensorProduct Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.Be2 GlobalTheory.ChF
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.Ar.GR
open ReciprocityTheory.ChartRestriction.G.Chart (spMap_left spMap_id)
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rf
variable {R₀ O : Type} [CommRing R₀] [CommRing O] [Algebra R₀ O]
  {G : Over (Spec (CommRingCat.of R₀))} [GrpObj G]
  {G' : Over (Spec (CommRingCat.of O))} [GrpObj G'] {ψ : G'.left ⟶ G.left}
variable (h : Geo.Tor.IsGrpPullback G' G (Spec.map (CommRingCat.ofHom (algebraMap R₀ O))) ψ)
  {S : Type} [CommRing S] [Algebra O S] [Algebra R₀ S] [IsScalarTower R₀ O S]
namespace PositivityTheory.HtPt.Rf
theorem _root_.solution (x : sp (R₀ := O) S ⟶ G') (n : ℕ) : down h x ^ n = 1 ↔ x ^ n = 1 := by
  have h1 : down h (1 : sp (R₀ := O) S ⟶ G') = 1 := by
    have hm := down_mul h (1 : sp (R₀ := O) S ⟶ G') 1
    rw [_root_.one_mul] at hm
    have hm' : down h (1 : sp (R₀ := O) S ⟶ G') * down h 1 = down h 1 * 1 := by
      rw [_root_.mul_one, ← hm]
    exact mul_left_cancel hm'
  have hp : ∀ m : ℕ, down h (x ^ m) = down h x ^ m := by
    intro m
    induction m with
    | zero => rw [_root_.pow_zero, _root_.pow_zero, h1]
    | succ m ih => rw [_root_.pow_succ, _root_.pow_succ, down_mul, ih]
  rw [← hp, ← h1, (down_bij h).1.eq_iff]
end PositivityTheory.HtPt.Rf
