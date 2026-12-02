-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ForSecondHalf_FibreIncomp_full_2582686f02d6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:12:04.183004+00:00
-- url     : https://prove2.me/submissions/b733aee7-77e4-4184-932a-7588c3befecd

import Mathlib
import Definitions.hex_87.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_FibreIncompTrdeg
import Definitions.hex_1f.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreIncomp
import Definitions.hex_ac.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsMultiProjPrimeImageZ
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_51.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsMultiHomogIdealChain
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
import Definitions.hex_88.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_FibreIncomp
import Theorems.hex_17.hex_29.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_FibreIncompressibility_card_add_card_forgottenBlocks_417d84efc882
import Theorems.hex_20.hex_01.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_FibreIncompressibility_dim_add_card_le_d24c209910fd
import Theorems.hex_55.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_divSuppArith


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GroundTheory.Heights₂.Heights.Inter.PointVertical
open FibreIncompressibility
namespace GroundTheory.Heights₂.Heights.ForSecondHalf
namespace FibreIncomp
theorem _root_.solution : Inter.FibreIncomp.Statement := by
  intro K _ ι _ K' _ ι' _ κ v P' n s α W hv hP' hQ hs hsQ hW W₁ W₂ hW₁ hW₂ h12
  classical
  by_contra hne
  obtain ⟨f, hf2, hf1⟩ := SetLike.exists_of_lt (lt_of_le_of_ne h12 hne)
  have := hP'.2.1.1
  have := hW₁.1.1
  have hsW : s ∈ W := hW.1.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self s))
  have hs1 : rename v s ∈ W₁ := by
    have h : s ∈ imageZ v W₁ := hW₁.2.2 ▸ hsW
    exact h
  have hsP : rename v s ∉ P' := hsQ
  have hB : ringKrullDim (MRing ι' ⧸ W₁) + 1 ≤ ringKrullDim (MRing ι' ⧸ P') :=
    ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor hW₁.2.1) (Ideal.Quotient.factor_surjective _)
      (r := Ideal.Quotient.mk P' (rename v s))
      (mem_nonZeroDivisors_of_ne_zero (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]))
      (by rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]; exact hs1)
  have h21 : ringKrullDim (MRing ι' ⧸ W₂) + 1 ≤ ringKrullDim (MRing ι' ⧸ W₁) :=
    ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor h12) (Ideal.Quotient.factor_surjective _)
      (r := Ideal.Quotient.mk W₁ f)
      (mem_nonZeroDivisors_of_ne_zero (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]))
      (by rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]; exact hf2)
  have hsec : IsSectionOn (imageZ v P') (HermLine.sqMetric (ι := ι) α) s := ⟨α, fun _ => rfl, hs, hsQ⟩
  have hA := divSuppArith K ι (imageZ v P') n _ _ W hQ hsec hW
  have hdW : ringKrullDim (MRing ι ⧸ W) = ((n + Fintype.card K : ℕ) : WithBot ℕ∞) := by
    by_cases hh : IsHorizontal W
    · exact (hA.1 hh).2.2.2
    · exact (hA.2 hh).2.2
  have hlow := dim_add_card_le hv hW₂.1
  rw [hW₂.2.2, hdW] at hlow
  rw [hP'.2.2.2] at hB
  have hcard := card_add_card_forgottenBlocks hv.1
  have hchain : ((n + Fintype.card K + Fintype.card (FibreBlock κ) + 1 + 1 : ℕ) : WithBot ℕ∞) ≤
      ((n + 1 + Fintype.card K' : ℕ) : WithBot ℕ∞) := by
    calc ((n + Fintype.card K + Fintype.card (FibreBlock κ) + 1 + 1 : ℕ) : WithBot ℕ∞)
        = ((n + Fintype.card K : ℕ) : WithBot ℕ∞) + (Fintype.card (FibreBlock κ) : WithBot ℕ∞) + 1 + 1 := by
          push_cast
          rfl
      _ ≤ ringKrullDim (MRing ι' ⧸ W₂) + 1 + 1 := by gcongr
      _ ≤ ringKrullDim (MRing ι' ⧸ W₁) + 1 := by gcongr
      _ ≤ _ := hB
  have : n + Fintype.card K + Fintype.card (FibreBlock κ) + 1 + 1 ≤ n + 1 + Fintype.card K' := by
    exact_mod_cast hchain
  omega
end FibreIncomp
end GroundTheory.Heights₂.Heights.ForSecondHalf
