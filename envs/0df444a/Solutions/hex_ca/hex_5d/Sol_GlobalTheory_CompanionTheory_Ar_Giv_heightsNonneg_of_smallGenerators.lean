-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.heightsNonneg_of_smallGenerators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:09:07.246817+00:00
-- url     : https://prove2.me/submissions/359083a3-ff5f-46e7-a43b-04b9780a55dc

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_1c.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPieceDegree
import Definitions.hex_a9.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEmbeddingPieces
import Definitions.hex_b9.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Statements
import Definitions.hex_b0.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPushDown
import Definitions.hex_4f.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallSectionPointHeight
import Definitions.hex_33.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionOrderAtPoint
import Definitions.hex_d9.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PBoundedSectionTransfer
import Definitions.hex_00.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HeightsNonnegOfIntersectionSystem
import Theorems.hex_67.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_Giv_xpow_notMem
import Theorems.hex_62.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_Giv_exists_form_notMem
import Theorems.hex_66.hex_36.Thm_GlobalTheory_CompanionTheory_Ar_Giv_height_nonneg_of_forms
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_0b.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocalRep_isMultiHomog_mul_3515ad386550
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_61.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_isMultiHomog_mul_54a3e4a2e43a
import Theorems.hex_19.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionPointHeight_chartLat_le_chartLatNm_46d95a69c5af
import Theorems.hex_a3.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionPointHeight_coord_ne_zero_02026b16ed79
import Theorems.hex_09.hex_53.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_isMultiHomog_mul_ddd5d64f2d45
import Theorems.hex_f4.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_Inter_AvoidRing_isMultiHomog_mul_92fa4aba8533
import Theorems.hex_21.hex_41.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isMultiHomog_mul_0d39b8f19b1f
import Theorems.hex_34.hex_15.Thm_P2M_GroundTheory_Heights__Heights_Targets_BoundedSectionTransfer_chart_iff_e45c5732aaf1
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_09.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_TraceNormBounds_coord_ne_zero
import Theorems.hex_7b.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isMultiHomog_mul
import Theorems.hex_81.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isMultiHomog_xpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I2 Filter Topology NumberField
open GroundTheory.Heights₂.Heights.Targets.BoundedSectionTransfer
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution :
    ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
      (y : (Σ k, ι k) → Ω) (D : ℕ) (A : HermLine ι) (II : IntersectionSystem) (q : ℕ) (w : Fin q → Ω),
      IsIntersectionSystem II → IsArithVar (mCoordIdeal y) (D + 1) → Birational y → IsSmoothHerm A →
      (∀ j, w j ∈ chartLat y A.a 1) → KH.GeneratesOn y A.a w →
      (∀ j, IsSmallH (mCoordIdeal y) y A 1 (w j)) → HeightsNonneg II (mCoordIdeal y) A := by
  intro K _ ι _ Ω _ y D A II q w hII _ _ hA hw hgen hsmall W hW hPW
  classical
  obtain ⟨hWp, -, hWr⟩ := hW.2.1
  choose c hcW using hWr
  have hyc : ∀ k, y ⟨k, c k⟩ ≠ 0 := fun k ↦ GroundTheory.Heights₂.Heights.HilbertSamuel.SmallSectionPointHeight.coord_ne_zero fun h ↦ hcW k (hPW h)
  obtain ⟨u, hu, hsum⟩ := hgen c hyc
  have hv : ∀ j, w j * ∏ k, y ⟨k, c k⟩ ^ (-A.a k) ∈ chartRingZ y c := fun j ↦ by
    simpa using hw j c hyc
  obtain ⟨j, δ, g, hg, hgW, hgv⟩ := exists_form_notMem hPW hWp hcW hyc hu hv hsum
  have hGH := (chart_iff y c hyc A.a (w j) g δ).1 hgv
  have hmem : w j ∈ chartLatNm y A.a 1 := GroundTheory.Heights₂.Heights.HilbertSamuel.SmallSectionPointHeight.chartLat_le_chartLatNm y A.a 1 (hw j)
  refine height_nonneg_of_forms hII hW hPW hA le_rfl hmem (hsmall j)
    (isMultiHomog_mul hg (isMultiHomog_xpow c _)) (isMultiHomog_xpow c _) (fun k ↦ ?_) hGH ?_
    (xpow_notMem hWp hcW _)
  · have := Int.toNat_sub_toNat_neg (A.a k)
    simp only [Pi.add_apply, Nat.cast_add, Nat.cast_one, one_mul]
    linarith
  · intro h
    rcases hWp.mem_or_mem h with h | h
    · exact hgW h
    · exact xpow_notMem hWp hcW _ h
end GlobalTheory.CompanionTheory.Ar.Giv
