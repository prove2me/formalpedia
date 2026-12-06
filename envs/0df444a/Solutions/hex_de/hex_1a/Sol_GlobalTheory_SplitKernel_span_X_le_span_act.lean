-- Prove2me | solution 1 for GlobalTheory.SplitKernel.span_X_le_span_act
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:57:10.860837+00:00
-- url     : https://prove2.me/submissions/b09d6f82-995d-433d-a026-80bd1394859f

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_82.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FiniteHeightFormalGroupUniformisedModel
import Definitions.hex_a1.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupPointsOfIntegralChartSpec
import Definitions.hex_e9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalModuleMatrixApplyPointsActionLaws
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupLawCompMulNZero
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosure
import Definitions.hex_6c.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MvPowerSeriesMemMapCOfCoeffMem
import Definitions.hex_c1.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsToJetEq
import Definitions.hex_df.hex_a7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_DualLiftInjective
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_ce.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SplitKernelFormalGroupOfRationalTorsion
import Theorems.hex_1e.hex_e7.Thm_GlobalTheory_FormalIsogeny_mem_maximalIdeal_iff_constantCoeff
import Theorems.hex_fb.hex_d3.Thm_GlobalTheory_SplitKernel_dLin_act_natCast
import Theorems.hex_ab.hex_d7.Thm_GlobalTheory_algHom_mem_pow_of_le_order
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
open GlobalTheory GlobalTheory.SplitKernel
open IsLocalRing MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PlaceInt
open ReciprocityTheory.ChartRestriction.G.TB (dLin)
variable {V : Type} [CommRing V] {d : ℕ}
variable {O : Type} [CommRing O] [StarRing O]
theorem solution [IsLocalRing V] (B : FB V d O) (N : ℕ) (hN : IsUnit (N : V)) :
    Ideal.span (Set.range (X : Fin 1 × Fin d → PS V 1 d)) ≤ Ideal.span (Set.range (B.A.act (N : O))) := by
  classical
  set I := Ideal.span (Set.range (X : Fin 1 × Fin d → PS V 1 d)) with hI
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := I) (Submodule.fg_span (Set.finite_range _)) ?_ ?_
  · refine le_trans ?_ (maximalIdeal_le_jacobson _)
    rw [hI, Ideal.span_le]
    rintro _ ⟨p, rfl⟩
    exact GlobalTheory.FormalIsogeny.mem_maximalIdeal_iff_constantCoeff.2 (by simp)
  · rw [hI, Ideal.span_le, ← hI]
    rintro _ ⟨⟨z, i⟩, rfl⟩
    obtain rfl : z = 0 := Subsingleton.elim _ _
    have h2 : (C (N : V) * X (0, i) - B.A.act (N : O) i : PS V 1 d) ∈ I ^ 2 := by
      refine GlobalTheory.algHom_mem_pow_of_le_order (AlgHom.id V _) (K := I)
        (g := C (N : V) * X (0, i) - B.A.act (N : O) i)
        (fun p => Ideal.subset_span (Set.mem_range_self p)) (nat_le_order fun e he => ?_)
      rcases Nat.lt_succ_iff_lt_or_eq.1 he with h | h
      · obtain rfl : e = 0 := (Finsupp.degree_eq_zero_iff e).1 (by omega)
        simp [B.A.const]
      · obtain ⟨⟨z, j⟩, rfl⟩ : ∃ p, e = Finsupp.single p 1 := by
          obtain ⟨p, hp⟩ := (Finsupp.sum_eq_one_iff e).1 (by simpa [Finsupp.degree_apply, Finsupp.sum] using h)
          exact ⟨p, hp⟩
        obtain rfl : z = 0 := Subsingleton.elim _ _
        have := congrFun (congrFun (dLin_act_natCast B N) i) j
        change coeff (Finsupp.single ((0 : Fin 1), j) 1) (B.A.act (N : O) i) = _ at this
        rw [map_sub, this, coeff_C_mul, coeff_X]
        by_cases hij : i = j
        · subst hij; simp
        · have : Finsupp.single ((0 : Fin 1), j) 1 ≠ Finsupp.single ((0 : Fin 1), i) 1 := fun h =>
            hij (Prod.ext_iff.1 (Finsupp.single_left_injective one_ne_zero h)).2.symm
          simp [this, Matrix.one_apply_ne hij]
    obtain ⟨u, hu⟩ := hN
    have e : (X (0, i) : PS V 1 d) = C (↑u⁻¹ : V) * (B.A.act (N : O) i + (C (N : V) * X (0, i) - B.A.act (N : O) i)) := by
      rw [add_sub_cancel, ← mul_assoc, ← map_mul, ← hu, Units.inv_mul, map_one, one_mul]
    rw [SetLike.mem_coe, e]
    refine Ideal.mul_mem_left _ _ (Submodule.add_mem_sup (Ideal.subset_span ⟨i, rfl⟩) ?_)
    rwa [smul_eq_mul, ← sq]
