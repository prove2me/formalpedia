-- Prove2me | solution 1 for GlobalTheory.ZH.FibTorus.block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T07:50:40.449423+00:00
-- url     : https://prove2.me/submissions/b2f9259d-d7f0-4b9c-8dd0-17d7f9aecddc

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_4a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniqueIsRatio
import Definitions.hex_2c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsClosedImmersionBySectionsOfSpan
import Definitions.hex_fd.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsClosedImmersionAbelianPartBundleStatement
import Definitions.hex_d2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPartPartSec
import Definitions.hex_30.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EqOfWeightEq
import Definitions.hex_67.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPureWeightSectionNeZeroAtStatement
import Definitions.hex_d3.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPointTranslatePure
import Definitions.hex_00.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisUniqueMinAndSumsSeparated
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIsPowGrpSplitTorus
import Definitions.hex_1c.hex_09.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyTorusExtensionOfIsGt
import Definitions.hex_c6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorusActionWeightedCharts
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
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
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.FibTorus
open GlobalTheory.ZJ
namespace GlobalTheory.ZH.FibTorus
theorem _root_.solution {k I J C : Type} [Field k] [Fintype I] [Fintype J] (m : Matrix J J k) (hm : IsUnit m.det)
    (e : I ≃ J) (w' : I → C) (w : J → C) (h : ∀ i j, m (e i) j ≠ 0 → w' i = w j) (c : C) (a : J → k)
    (ha : ∀ j, a j ≠ 0 → w j = c) :
    ∃ b : {i // w' i = c} → k, ∀ j, a j = ∑ i, b i * m (e i.1) j := by
  let b := Matrix.vecMul a m⁻¹
  have hb : Matrix.vecMul b m = a := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hm, Matrix.vecMul_one]
  refine ⟨fun i => b (e i.1), fun j => ?_⟩
  by_cases hj : w j = c
  · have h1 : a j = ∑ i, b (e i) * m (e i) j := by
      rw [← hb, Matrix.vecMul, dotProduct]
      exact (e.sum_comp fun i => b i * m i j).symm
    rw [h1, ← Fintype.sum_subtype_add_sum_subtype (fun i => w' i = c)]
    rw [Finset.sum_eq_zero (s := (Finset.univ : Finset {i // ¬ w' i = c})), add_zero]
    intro i _
    have : m (e i.1) j = 0 := by
      by_contra hne
      exact i.2 ((h _ _ hne).trans hj)
    rw [this, mul_zero]
  · have h1 : a j = 0 := by
      by_contra hne
      exact hj (ha j hne)
    rw [h1, Finset.sum_eq_zero]
    intro i _
    have : m (e i.1) j = 0 := by
      by_contra hne
      exact hj ((h _ _ hne).symm.trans i.2)
    rw [this, mul_zero]
end GlobalTheory.ZH.FibTorus
