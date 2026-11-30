-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_GeometricArithmeticNumbers_proof_38982a8fd0ce
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:40:47.603416+00:00
-- url     : https://prove2.me/submissions/1ca9a0a8-a7c7-4c7c-8129-4f504e696f0c

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_ac.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_StatementsFibreCompDimZ
import Definitions.hex_ec.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_GeoNum
import Definitions.hex_f6.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CycDim
import Definitions.hex_91.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Imports
import Theorems.hex_78.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_ArithVariety_isHorizontal_cfaf0a26d8e3
import Theorems.hex_36.hex_19.Thm_P2M_GroundTheory_Heights__Heights_Bridge_intNum_map_eq_geoNum_ae1207418c56
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_68.hex_f9.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_cyc_isMultiHomogIdeal_of_mem_minimalPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial ReciprocityTheory.ChartRestriction.G
namespace GroundTheory.Heights₂.Heights
namespace GeometricArithmeticNumbers
theorem _root_.solution (hF : WeightedDegree.Statement) (hZ : FibreCompDimZ.Statement) :
    GeometricArithmeticNumbers.Statement := by
  intro ι _ _ n P D hdim a p hp
  rw [hF ι n P D hdim a p, NumbersDVR.cycEval, finsum_mem_def]
  refine finsum_congr fun W ↦ ?_
  by_cases hW : W ∈ Geo.divSupp (ι := blockIdx n) P.ideal (C (p : ℤ))
  · rw [Set.indicator_of_mem hW]
    have hW' : W ∈ (P.ideal ⊔ Ideal.span {C (p : ℤ)}).minimalPrimes ∧ NumbersDVR.IsRelevant W := hW
    have hWp : W.IsPrime := hW.1.1.1
    have hpW : (C (p : ℤ) : MvPolynomial (Coord n) ℤ) ∈ W :=
      hW.1.1.2 (Ideal.mem_sup_right (Ideal.subset_span rfl))
    have hC : Geo.IsMultiHomog (ι := blockIdx n) (C (p : ℤ) : MvPolynomial (Coord n) ℤ) 0 := by
      intro m hm k
      have h0 := MvPolynomial.mem_support_iff.mp hm
      rw [coeff_C] at h0
      split_ifs at h0 with h
      · subst h
        simp
      · exact absurd rfl h0
    have hMP : Geo.IsMultiProjPrime (ι := blockIdx n) W :=
      ⟨hWp, ReciprocityTheory.ChartRestriction.G.AI.I1.cyc_isMultiHomogIdeal_of_mem_minimalPrimes
        P.isMultiProjPrime.2.1 hC hW.1, hW.2⟩
    have hdimW : ringKrullDim (Geo.MRing (blockIdx n) ⧸ W) =
        ((D + Fintype.card ι : ℕ) : WithBot ℕ∞) := by
      refine hZ (Coord n) P.ideal P.isPrime P.isHorizontal (D + Fintype.card ι) p hp.out ?_ W hW.1
      rw [show D + Fintype.card ι + 1 = D + 1 + Fintype.card ι by omega]
      exact hdim
    have hm : Geo.multAt (ι := blockIdx n) (P.ideal ⊔ Ideal.span {C (p : ℤ)}) W =
        (NumbersDVR.multAt (P.ideal ⊔ Ideal.span {C (p : ℤ)}) W).toNat := by
      rw [Geo.multAt, dif_pos hWp]
      rfl
    rw [NumbersDVR.divCycle, dif_pos hW', hm,
      Bridge.intNum_map_eq_geoNum p D W hMP hpW hdimW a]
  · have hW' : ¬(W ∈ (P.ideal ⊔ Ideal.span {C (p : ℤ)}).minimalPrimes ∧ NumbersDVR.IsRelevant W) := hW
    rw [Set.indicator_of_notMem hW, NumbersDVR.divCycle, dif_neg hW', zero_mul]
end GeometricArithmeticNumbers
end GroundTheory.Heights₂.Heights
