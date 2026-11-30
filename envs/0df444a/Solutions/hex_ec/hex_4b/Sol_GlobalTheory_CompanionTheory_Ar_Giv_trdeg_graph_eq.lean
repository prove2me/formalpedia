-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.trdeg_graph_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:29:53.035021+00:00
-- url     : https://prove2.me/submissions/cfb87cbb-071d-4ce0-899e-7a009cc673a7

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_f3.hex_bf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_EqSumMultihomogeneousComponents
import Definitions.hex_ce.hex_8f.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_FibreDimB
import Definitions.hex_d9.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GraphIdealArithmeticVarietyImage
import Theorems.hex_2b.hex_df.Thm_GlobalTheory_CompanionTheory_Ar_Giv_ker_aeval_graphPt
import Theorems.hex_3a.hex_79.Thm_GlobalTheory_CompanionTheory_Ar_Giv_graphPt_gen
import Theorems.hex_cd.hex_41.Thm_GroundTheory_Arith_Abelian_Jacobian_trdeg_eq_of_isFractionRing
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_8f.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_FibreDimB_trdeg_eq_of_gen_73b4ff196423
import Theorems.hex_b1.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_FibreDimB_trdeg_eq_of_isFractionRing_c949fe48d386
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508



set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K₂ : Type} [Fintype K₂] {ι₂ : K₂ → Type} [∀ k, Fintype (ι₂ k)]
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution (P : Ideal (MRing ι)) [P.IsPrime] (g : (Σ k, ι₂ k) → MRing ι)
    (L : Type) [Field L] [Algebra (MvPolynomial K₂ (MRing ι ⧸ P)) L]
    [IsFractionRing (MvPolynomial K₂ (MRing ι ⧸ P)) L] (hne : ∀ k₂, ∃ j, g ⟨k₂, j⟩ ∉ P)
    (hB : Function.Injective (algebraMap ℤ (MvPolynomial K₂ (MRing ι ⧸ P)))) :
    Algebra.trdeg ℤ (MRing (Sum.elim ι ι₂) ⧸ graphIdeal P g) =
      @Algebra.trdeg ℤ (MvPolynomial K₂ (MRing ι ⧸ P)) _ _ (Ring.toIntAlgebra _) := by
  have hZ : Function.Injective (algebraMap ℤ L) := fun a b h =>
    hB (IsFractionRing.injective (MvPolynomial K₂ (MRing ι ⧸ P)) L
      (by simpa only [eq_intCast, map_intCast] using h))
  rw [← GroundTheory.Heights₂.Heights.ForSecondHalf.FibreDimB.trdeg_eq_of_gen (graphPt P g L) (graphIdeal P g)
    (ker_aeval_graphPt P g L) hZ (graphPt_gen P g L hne)]
  exact GroundTheory.Heights₂.Heights.ForSecondHalf.FibreDimB.trdeg_eq_of_isFractionRing _ L hB
end GlobalTheory.CompanionTheory.Ar.Giv
