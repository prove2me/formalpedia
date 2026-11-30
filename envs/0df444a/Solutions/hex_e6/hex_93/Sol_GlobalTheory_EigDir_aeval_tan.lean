-- Prove2me | solution 1 for GlobalTheory.EigDir.aeval_tan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:52:32.262215+00:00
-- url     : https://prove2.me/submissions/c8034463-b559-454c-bf53-afe4de920d8a

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_90.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CoeffSingleLawAdd
import Definitions.hex_b3.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GlobalBasisAlgebra
import Definitions.hex_34.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartDirectionsAreEigenvectors
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open GlobalTheory GlobalTheory.EigDir
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.FrameTangent
variable {S : Type} [CommRing S] {κ : Type}
namespace GlobalTheory.EigDir
theorem _root_.solution [Fintype κ] [DecidableEq κ] (v : κ → S) (P : MvPolynomial κ S) :
    MvPolynomial.aeval (fun i => v i • (DualNumber.eps : DualNumber S)) P =
      algebraMap S (DualNumber S) (MvPolynomial.constantCoeff P) +
        (∑ i, MvPolynomial.coeff (Finsupp.single i 1) P * v i) • (DualNumber.eps : DualNumber S) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : ∀ i, MvPolynomial.coeff (Finsupp.single i 1) (MvPolynomial.C a : MvPolynomial κ S) = 0 := fun i => by
      rw [MvPolynomial.coeff_C, if_neg (Finsupp.single_ne_zero.2 one_ne_zero).symm]
    simp [h]
  | add p q hp hq =>
    rw [map_add, hp, hq, map_add, map_add]
    simp only [MvPolynomial.coeff_add, add_mul, Finset.sum_add_distrib, add_smul]
    abel
  | mul_X p n hp =>
    rw [map_mul, hp, MvPolynomial.aeval_X]
    have hc : ∀ i, MvPolynomial.coeff (Finsupp.single i 1) (p * MvPolynomial.X n) =
        if i = n then MvPolynomial.constantCoeff p else 0 := by
      intro i
      rw [MvPolynomial.coeff_mul_X']
      by_cases h : i = n
      · subst h
        rw [if_pos (by simp), if_pos rfl, tsub_self, MvPolynomial.constantCoeff_eq]
      · rw [if_neg (by simp [Ne.symm h]), if_neg h]
    simp only [hc, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, map_mul,
      MvPolynomial.constantCoeff_X, mul_zero, map_zero, zero_add]
    apply TrivSqZeroExt.ext <;> simp [Algebra.smul_def, TrivSqZeroExt.algebraMap_eq_inl, mul_comm]
end GlobalTheory.EigDir
