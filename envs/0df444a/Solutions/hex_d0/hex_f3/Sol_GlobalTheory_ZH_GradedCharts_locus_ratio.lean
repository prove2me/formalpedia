-- Prove2me | solution 1 for GlobalTheory.ZH.GradedCharts.locus_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:59:15.503583+00:00
-- url     : https://prove2.me/submissions/fb2c0b89-337a-41e1-9f89-1e9b4cdaa6af

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_e9.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisAdaptedToIdempotents
import Definitions.hex_28.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisLatticeNear
import Definitions.hex_9e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsMaximalComapMaximalIdealOO
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_4a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniqueIsRatio
import Definitions.hex_ae.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisedTestDimensionsAndSplitFibre
import Definitions.hex_a6.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNeZeroOfLe
import Definitions.hex_31.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LePreimageOpenPartIffTestCoordinates
import Definitions.hex_97.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomGenericPoint
import Definitions.hex_3e.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanRowsClassZeroEqInvariantStatement
import Definitions.hex_fc.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGeometricTestMapClassicalPointStatement
import Definitions.hex_7d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsoSpecialFibreTestGeometricTestStatement
import Definitions.hex_78.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorusActionWeightedChartsStatement
import Definitions.hex_ce.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LeOfClosedPoints
import Theorems.hex_b4.hex_e3.Thm_GlobalTheory_ZH_GradedCharts_le_of_closedPoints
import Theorems.hex_1e.hex_97.Thm_GlobalTheory_Cartier_IsRegularFn_mul_right_cancel
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_47.hex_be.Thm_GlobalTheory_ZH_CrdCalc_crd_isUnit_iff
import Theorems.hex_22.hex_d7.Thm_GlobalTheory_ZH_CrdCalc_crd_ratio
import Theorems.hex_90.hex_62.Thm_GlobalTheory_ZH_CrdCalc_isUnit_valR_iff
import Theorems.hex_e7.hex_82.Thm_GlobalTheory_ZH_CrdCalc_top_le_iff
import Theorems.hex_99.hex_a2.Thm_GlobalTheory_ZH_CrdCalc_valR_eq
import Theorems.hex_97.hex_fb.Thm_GlobalTheory_ZH_CrdCalc_valR_res
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.GradedCharts
open GlobalTheory.ProjSpace GlobalTheory.ZJ Matrix
variable {X Y : Scheme.{0}}
namespace GlobalTheory.ZH.GradedCharts
theorem _root_.solution {k : Type} [Field k] [IsAlgClosed k] [IsReduced Y] (π : Y ⟶ Sp k) [LocallyOfFiniteType π]
    (φ : Y ⟶ X) {H : LB X} {H' : LB Y} {J : Type} (s : J → H.Sec) (F : J → H'.Sec)
    (h : ∀ x : Sp k ⟶ Y, x ≫ π = 𝟙 _ → ∃ v, Crd H' F x v ∧ Crd H s (x ≫ φ) v) (i : J) :
    φ ⁻¹ᵁ nonzeroLocus (s i) = nonzeroLocus (F i) ∧ ∀ j, IsRatio (F j) (F i) (φ ⁻¹ᵁ nonzeroLocus (s i))
      ((φ.app (nonzeroLocus (s i))).hom (secRatio (s i) (s j))) := by
  have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace π
  have key : ∀ y (hc : IsClosed ({y} : Set Y)) (U : Y.Opens), ⊤ ≤ pointOfClosedPoint π y hc ⁻¹ᵁ U ↔ y ∈ U :=
    fun y hc U => (CrdCalc.top_le_iff _ _).trans
      (iff_of_eq (congrArg (· ∈ U) (pointOfClosedPoint_apply π y hc _)))
  have e : φ ⁻¹ᵁ nonzeroLocus (s i) = nonzeroLocus (F i) := by
    have : ∀ y, IsClosed ({y} : Set Y) → (y ∈ φ ⁻¹ᵁ nonzeroLocus (s i) ↔ y ∈ nonzeroLocus (F i)) := by
      intro y hc
      obtain ⟨v, h1, h2⟩ := h _ (pointOfClosedPoint_comp π y hc)
      rw [← key y hc, ← key y hc, ← CrdCalc.crd_isUnit_iff i h1]
      exact (CrdCalc.crd_isUnit_iff i h2).symm
    exact le_antisymm (le_of_closedPoints fun y hc => (this y hc).1) (le_of_closedPoints fun y hc => (this y hc).2)
  refine ⟨e, fun j => ?_⟩
  have e2 : (φ.app (nonzeroLocus (s i))).hom (secRatio (s i) (s j)) = resG Y e.le (secRatio (F i) (F j)) := by
    rw [← sub_eq_zero, ← basicOpen_eq_bot_iff, eq_bot_iff]
    refine le_of_closedPoints fun y hc hy => ?_
    obtain ⟨v, h1, h2⟩ := h _ (pointOfClosedPoint_comp π y hc)
    have hU := (key y hc _).2 (Y.basicOpen_le _ hy)
    have hu := (CrdCalc.isUnit_valR_iff _ _ hU _).2 ((key y hc _).2 hy)
    have hi := (CrdCalc.crd_isUnit_iff i h2).2 hU
    have r1 := CrdCalc.crd_ratio h1 (secRatio_spec (F i) (F j)) ((CrdCalc.crd_isUnit_iff i h1).1 hi)
    have r2 := CrdCalc.crd_ratio h2 (secRatio_spec (s i) (s j)) hU
    rw [CrdCalc.valR_eq _ _ hU, map_sub, ← CrdCalc.valR_eq, ← CrdCalc.valR_eq, CrdCalc.valR_res _ _ hU,
      ← GlobalTheory.Points.valR_comp, hi.mul_right_cancel (r1.symm.trans r2), sub_self] at hu
    exact (not_isUnit_zero hu).elim
  intro l
  rw [e2, GlobalTheory.Cartier.resG_resG]
  exact secRatio_on (F i) (F j) l (inf_le_left.trans e.le) inf_le_right
end GlobalTheory.ZH.GradedCharts
