-- Prove2me | solution 1 for OAI.SharpPlanar.residual_finite_exterior_0_g
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-09T04:35:37.061536+00:00
-- url     : https://prove2.me/submissions/e8a80a27-814e-4481-82b5-4f6205b9c9c7

import Mathlib
import Definitions.hex_1d.hex_c2.Def_OAIQ098G006
import Definitions.hex_4d.hex_d0.Def_OAIQ098G079
import Definitions.hex_2b.hex_c3.Def_OAIQ098G091
import Definitions.hex_09.hex_b0.Def_OAIQ098G383
import Definitions.hex_a9.hex_b6.Def_OAIQ098G411
import Definitions.hex_c2.hex_22.Def_OAIQ098G928
import Definitions.hex_8d.hex_75.Def_OAIQ098G1556
import Definitions.hex_a2.hex_a7.Def_OAIQ098G1560
import Definitions.hex_78.hex_ac.Def_OAIQ098G1584
import Definitions.hex_36.hex_a5.Def_OAIQ098G1654
import Definitions.hex_f7.hex_67.Def_OAIQ098G1658
import Definitions.hex_e9.hex_59.Def_OAIQ098G1665
import Definitions.hex_ef.hex_af.Def_OAIQ098G1682
import Definitions.hex_01.hex_f2.Def_OAIQ098G1691
import Definitions.hex_6f.hex_25.Def_OAIQ098G1693
import Definitions.hex_53.hex_df.Def_OAIQ098G1696
import Theorems.hex_42.hex_39.Thm_OAI_SharpPlanar_CachedData_atomPoint0_contains_g
import Theorems.hex_4e.hex_e2.Thm_OAI_SharpPlanar_CachedData_atomPoint1_contains_g
import Theorems.hex_49.hex_b5.Thm_OAI_SharpPlanar_CachedData_atomPoint2_contains_g
import Theorems.hex_a8.hex_34.Thm_OAI_SharpPlanar_CachedData_atomPoint3_contains_g
import Theorems.hex_23.hex_9e.Thm_OAI_SharpPlanar_CachedData_atomPoint4_contains_g
import Theorems.hex_c5.hex_98.Thm_OAI_SharpPlanar_CachedData_atomPoint5_contains_g
import Theorems.hex_28.hex_26.Thm_OAI_SharpPlanar_CachedData_atomPoint6_contains_g
import Theorems.hex_68.hex_88.Thm_OAI_SharpPlanar_CachedData_density1_contains_g
import Theorems.hex_96.hex_69.Thm_OAI_SharpPlanar_CachedData_kernel19_0_contains_g
import Theorems.hex_32.hex_8e.Thm_OAI_SharpPlanar_CachedData_kernel21_0_contains_g
import Theorems.hex_7c.hex_b3.Thm_OAI_SharpPlanar_CachedData_kernel28_0_contains_g
import Theorems.hex_32.hex_74.Thm_OAI_SharpPlanar_CachedData_kernel7_0_contains_g
import Theorems.hex_ae.hex_ad.Thm_OAI_SharpPlanar_CachedData_tm1_12_0_KContains_g
import Theorems.hex_f8.hex_e8.Thm_OAI_SharpPlanar_CachedData_tm1_21_0_sums_eq_g
import Theorems.hex_80.hex_6c.Thm_OAI_SharpPlanar_CachedData_tm1_28_0_sums_eq_g
import Theorems.hex_31.hex_de.Thm_OAI_SharpPlanar_CachedData_tm1_7_0_sums_eq_g
import Theorems.hex_5b.hex_25.Thm_OAI_SharpPlanar_IntegerBasis_coefficientBox_contains_g
import Theorems.hex_e8.hex_8a.Thm_OAI_SharpPlanar_IntegerBasis_pointLambda_eq_g
import Theorems.hex_f5.hex_3a.Thm_OAI_SharpPlanar_IntegerBasis_pointZ_eq_g
import Theorems.hex_d8.hex_b9.Thm_OAI_SharpPlanar_IntegerIntervals_CBox_contains_add_g
import Theorems.hex_c1.hex_84.Thm_OAI_SharpPlanar_IntegerIntervals_CBox_contains_mul_g
import Theorems.hex_28.hex_af.Thm_OAI_SharpPlanar_IntegerIntervals_CBox_contains_powFast_g
import Theorems.hex_3c.hex_f8.Thm_OAI_SharpPlanar_IntegerIntervals_CBox_contains_scale_g
import Theorems.hex_61.hex_c0.Thm_OAI_SharpPlanar_IntegerIntervals_RBox_abs_bound_g
import Theorems.hex_fe.hex_a4.Thm_OAI_SharpPlanar_IntegerIntervals_RBox_contains_add_g
import Theorems.hex_d2.hex_2e.Thm_OAI_SharpPlanar_IntegerIntervals_RBox_contains_mul_g
import Theorems.hex_79.hex_8f.Thm_OAI_SharpPlanar_IntegerIntervals_RBox_contains_rat_g
import Theorems.hex_84.hex_1f.Thm_OAI_SharpPlanar_IntegerIntervals_precision_pos_g
import Theorems.hex_ac.hex_f6.Thm_OAI_SharpPlanar_Numerical_inflate_contains_g
import Theorems.hex_4e.hex_58.Thm_OAI_SharpPlanar_Numerical_qiBox_contains_g
import Theorems.hex_8a.hex_28.Thm_OAI_SharpPlanar_Residual100_bound0_0_g
import Theorems.hex_28.hex_0c.Thm_OAI_SharpPlanar_Residual100_bound0_1_g
import Theorems.hex_89.hex_e0.Thm_OAI_SharpPlanar_Residual12_bound0_1_g
import Theorems.hex_4f.hex_4a.Thm_OAI_SharpPlanar_Residual13_bound0_0_g
import Theorems.hex_27.hex_34.Thm_OAI_SharpPlanar_Residual13_bound0_1_g
import Theorems.hex_05.hex_f2.Thm_OAI_SharpPlanar_Residual15_bound0_0_g
import Theorems.hex_78.hex_e2.Thm_OAI_SharpPlanar_Residual15_bound0_1_g
import Theorems.hex_b9.hex_f9.Thm_OAI_SharpPlanar_Residual16_bound0_0_g
import Theorems.hex_d8.hex_c2.Thm_OAI_SharpPlanar_Residual16_bound0_1_g
import Theorems.hex_d1.hex_d2.Thm_OAI_SharpPlanar_Residual19_bound0_1_g
import Theorems.hex_21.hex_ab.Thm_OAI_SharpPlanar_Residual21_bound0_1_g
import Theorems.hex_c2.hex_7c.Thm_OAI_SharpPlanar_Residual24_bound0_0_g
import Theorems.hex_57.hex_48.Thm_OAI_SharpPlanar_Residual24_bound0_1_g
import Theorems.hex_97.hex_9a.Thm_OAI_SharpPlanar_Residual25_bound0_0_g
import Theorems.hex_fd.hex_5c.Thm_OAI_SharpPlanar_Residual25_bound0_1_g
import Theorems.hex_58.hex_ac.Thm_OAI_SharpPlanar_Residual27_bound0_0_g
import Theorems.hex_df.hex_58.Thm_OAI_SharpPlanar_Residual27_bound0_1_g
import Theorems.hex_08.hex_e9.Thm_OAI_SharpPlanar_Residual28_bound0_1_g
import Theorems.hex_e9.hex_40.Thm_OAI_SharpPlanar_Residual31_bound0_0_g
import Theorems.hex_95.hex_b8.Thm_OAI_SharpPlanar_Residual31_bound0_1_g
import Theorems.hex_b0.hex_b9.Thm_OAI_SharpPlanar_Residual33_bound0_0_g
import Theorems.hex_df.hex_d6.Thm_OAI_SharpPlanar_Residual33_bound0_1_g
import Theorems.hex_49.hex_63.Thm_OAI_SharpPlanar_Residual36_bound0_0_g
import Theorems.hex_55.hex_3b.Thm_OAI_SharpPlanar_Residual36_bound0_1_g
import Theorems.hex_b3.hex_a2.Thm_OAI_SharpPlanar_Residual37_bound0_0_g
import Theorems.hex_f1.hex_c8.Thm_OAI_SharpPlanar_Residual37_bound0_1_g
import Theorems.hex_c3.hex_d2.Thm_OAI_SharpPlanar_Residual39_bound0_0_g
import Theorems.hex_5c.hex_cc.Thm_OAI_SharpPlanar_Residual39_bound0_1_g
import Theorems.hex_d0.hex_18.Thm_OAI_SharpPlanar_Residual40_bound0_0_g
import Theorems.hex_5e.hex_b5.Thm_OAI_SharpPlanar_Residual40_bound0_1_g
import Theorems.hex_e0.hex_12.Thm_OAI_SharpPlanar_Residual43_bound0_0_g
import Theorems.hex_ac.hex_cc.Thm_OAI_SharpPlanar_Residual43_bound0_1_g
import Theorems.hex_d8.hex_dd.Thm_OAI_SharpPlanar_Residual45_bound0_0_g
import Theorems.hex_f7.hex_3e.Thm_OAI_SharpPlanar_Residual45_bound0_1_g
import Theorems.hex_1b.hex_ef.Thm_OAI_SharpPlanar_Residual48_bound0_0_g
import Theorems.hex_5a.hex_ea.Thm_OAI_SharpPlanar_Residual48_bound0_1_g
import Theorems.hex_d7.hex_ef.Thm_OAI_SharpPlanar_Residual49_bound0_0_g
import Theorems.hex_58.hex_08.Thm_OAI_SharpPlanar_Residual49_bound0_1_g
import Theorems.hex_50.hex_09.Thm_OAI_SharpPlanar_Residual51_bound0_0_g
import Theorems.hex_8d.hex_1b.Thm_OAI_SharpPlanar_Residual51_bound0_1_g
import Theorems.hex_b7.hex_fd.Thm_OAI_SharpPlanar_Residual52_bound0_0_g
import Theorems.hex_01.hex_21.Thm_OAI_SharpPlanar_Residual52_bound0_1_g
import Theorems.hex_b2.hex_dd.Thm_OAI_SharpPlanar_Residual55_bound0_0_g
import Theorems.hex_bb.hex_c8.Thm_OAI_SharpPlanar_Residual55_bound0_1_g
import Theorems.hex_67.hex_69.Thm_OAI_SharpPlanar_Residual57_bound0_0_g
import Theorems.hex_d1.hex_ef.Thm_OAI_SharpPlanar_Residual57_bound0_1_g
import Theorems.hex_6e.hex_85.Thm_OAI_SharpPlanar_Residual60_bound0_0_g
import Theorems.hex_a7.hex_1d.Thm_OAI_SharpPlanar_Residual60_bound0_1_g
import Theorems.hex_c2.hex_8f.Thm_OAI_SharpPlanar_Residual61_bound0_0_g
import Theorems.hex_32.hex_0e.Thm_OAI_SharpPlanar_Residual61_bound0_1_g
import Theorems.hex_22.hex_ef.Thm_OAI_SharpPlanar_Residual63_bound0_0_g
import Theorems.hex_b2.hex_8d.Thm_OAI_SharpPlanar_Residual63_bound0_1_g
import Theorems.hex_8f.hex_fc.Thm_OAI_SharpPlanar_Residual64_bound0_0_g
import Theorems.hex_0b.hex_58.Thm_OAI_SharpPlanar_Residual64_bound0_1_g
import Theorems.hex_57.hex_a7.Thm_OAI_SharpPlanar_Residual67_bound0_0_g
import Theorems.hex_2f.hex_38.Thm_OAI_SharpPlanar_Residual67_bound0_1_g
import Theorems.hex_ce.hex_73.Thm_OAI_SharpPlanar_Residual69_bound0_0_g
import Theorems.hex_b7.hex_84.Thm_OAI_SharpPlanar_Residual69_bound0_1_g
import Theorems.hex_f4.hex_27.Thm_OAI_SharpPlanar_Residual7_bound0_1_g
import Theorems.hex_f1.hex_23.Thm_OAI_SharpPlanar_Residual72_bound0_0_g
import Theorems.hex_2e.hex_18.Thm_OAI_SharpPlanar_Residual72_bound0_1_g
import Theorems.hex_d5.hex_5c.Thm_OAI_SharpPlanar_Residual73_bound0_0_g
import Theorems.hex_b0.hex_d0.Thm_OAI_SharpPlanar_Residual73_bound0_1_g
import Theorems.hex_a1.hex_88.Thm_OAI_SharpPlanar_Residual75_bound0_0_g
import Theorems.hex_ff.hex_25.Thm_OAI_SharpPlanar_Residual75_bound0_1_g
import Theorems.hex_1a.hex_88.Thm_OAI_SharpPlanar_Residual76_bound0_0_g
import Theorems.hex_89.hex_06.Thm_OAI_SharpPlanar_Residual76_bound0_1_g
import Theorems.hex_06.hex_3c.Thm_OAI_SharpPlanar_Residual79_bound0_0_g
import Theorems.hex_20.hex_1b.Thm_OAI_SharpPlanar_Residual79_bound0_1_g
import Theorems.hex_4d.hex_24.Thm_OAI_SharpPlanar_Residual81_bound0_0_g
import Theorems.hex_13.hex_64.Thm_OAI_SharpPlanar_Residual81_bound0_1_g
import Theorems.hex_38.hex_ed.Thm_OAI_SharpPlanar_Residual84_bound0_0_g
import Theorems.hex_ae.hex_e0.Thm_OAI_SharpPlanar_Residual84_bound0_1_g
import Theorems.hex_25.hex_d0.Thm_OAI_SharpPlanar_Residual85_bound0_0_g
import Theorems.hex_98.hex_b3.Thm_OAI_SharpPlanar_Residual85_bound0_1_g
import Theorems.hex_92.hex_88.Thm_OAI_SharpPlanar_Residual87_bound0_0_g
import Theorems.hex_7e.hex_f9.Thm_OAI_SharpPlanar_Residual87_bound0_1_g
import Theorems.hex_be.hex_d8.Thm_OAI_SharpPlanar_Residual88_bound0_0_g
import Theorems.hex_bf.hex_33.Thm_OAI_SharpPlanar_Residual88_bound0_1_g
import Theorems.hex_4a.hex_2d.Thm_OAI_SharpPlanar_Residual9_bound0_0_g
import Theorems.hex_75.hex_53.Thm_OAI_SharpPlanar_Residual9_bound0_1_g
import Theorems.hex_80.hex_96.Thm_OAI_SharpPlanar_Residual91_bound0_0_g
import Theorems.hex_98.hex_8e.Thm_OAI_SharpPlanar_Residual91_bound0_1_g
import Theorems.hex_82.hex_2d.Thm_OAI_SharpPlanar_Residual93_bound0_0_g
import Theorems.hex_59.hex_ac.Thm_OAI_SharpPlanar_Residual93_bound0_1_g
import Theorems.hex_87.hex_e4.Thm_OAI_SharpPlanar_Residual96_bound0_0_g
import Theorems.hex_a2.hex_69.Thm_OAI_SharpPlanar_Residual96_bound0_1_g
import Theorems.hex_1b.hex_a5.Thm_OAI_SharpPlanar_Residual97_bound0_0_g
import Theorems.hex_16.hex_03.Thm_OAI_SharpPlanar_Residual97_bound0_1_g
import Theorems.hex_e7.hex_95.Thm_OAI_SharpPlanar_Residual99_bound0_0_g
import Theorems.hex_a6.hex_a9.Thm_OAI_SharpPlanar_Residual99_bound0_1_g
import Theorems.hex_1d.hex_90.Thm_OAI_SharpPlanar_cached_density_rule_contains_g
import Theorems.hex_00.hex_8c.Thm_OAI_SharpPlanar_complexLambda_ofReal_g
import Theorems.hex_c3.hex_79.Thm_OAI_SharpPlanar_complexZ_ofReal_g
import Theorems.hex_ad.hex_6d.Thm_OAI_SharpPlanar_tableMomentK_eq_g
import Theorems.hex_30.hex_f2.Thm_OAI_SharpPlanar_tableResidual_apply_g
import Theorems.hex_15.hex_8d.Thm_OAI_SharpPlanar_table_range_mass_g
import Theorems.hex_0d.hex_d9.Thm_OAI_SharpPlanar_transformedMoment_rule_error_g

section
-- module Solutions.OAIQ098_PP.PlanarPacking_BasisIntervals
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.IntegerIntervals

lemma zeroBox_contains : zeroBox.Contains 0 := by simp [zeroBox,CBox.Contains,RBox.Contains]
end SharpPlanar.IntegerIntervals

namespace SharpPlanar.IntegerBasis
open IntegerIntervals

lemma kernel0Box_contains {p : PointBox} {t : ℝ} (hp : p.Contains t) {m : ℕ}
    (hm : m < 128) : (kernel0Box p m).Contains
      (lambda t*Complex.exp (Complex.I*Real.pi*z t*m)) := by
  have he := CBox.contains_powFast_g hp.2.2.2.2 9 (4*m) (by omega)
  rw [← Complex.exp_nat_mul] at he
  have hz := CBox.contains_mul_g hp.2.1 he
  unfold kernel0Box
  convert hz using 1
  all_goals try with_reducible_and_instances rfl
  rw [pointLambda_eq_g,pointZ_eq_g]
  congr 2
  push_cast
  ring

end SharpPlanar.IntegerBasis

namespace SharpPlanar.IntegerIntervals

lemma finSum_contains {N : ℕ} {f : Fin N → CBox} {g : Fin N → ℂ}
    (h : ∀ i, (f i).Contains (g i)) : (finSum f).Contains (∑ i, g i) := by
  induction N with
  | zero => simpa [finSum] using zeroBox_contains
  | succ N ih =>
    rw [Fin.sum_univ_succ]
    exact CBox.contains_add_g (h 0) (ih (fun i => h i.succ))

end SharpPlanar.IntegerIntervals

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_MomentRecurrence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Recurrences for the direct and transformed Gaussian moments -/

namespace SharpPlanar
open ComplexConjugate
open IntegerIntervals IntegerBasis
lemma transformed_factor_zero_contains {a : CBox} {t : ℝ} {m : ℕ}
    (ha : a.Contains (lambda t*Complex.exp (Complex.I*Real.pi*z t*m))) :
    a.Contains (complexTransformedFactor m 1 0 t) := by
  simpa only [complexTransformedFactor,complexZ_ofReal_g,complexLambda_ofReal_g,pow_zero,
    Nat.factorial_zero,Nat.cast_one,div_one,mul_one,Complex.ofReal_natCast] using ha
end SharpPlanar

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_AtomKernels
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid
lemma atomPoints_contains (j : Fin 7) : (atomPoints j).Contains ((j.val:ℝ)/6) := by
  fin_cases j
  · simpa [atomPoints] using atomPoint0_contains_g
  · simpa [atomPoints] using atomPoint1_contains_g
  · simpa [atomPoints] using atomPoint2_contains_g
  · simpa [atomPoints] using atomPoint3_contains_g
  · simpa [atomPoints] using atomPoint4_contains_g
  · simpa [atomPoints] using atomPoint5_contains_g
  · simpa [atomPoints] using atomPoint6_contains_g
lemma atomKernel7_0_eq (j : Fin 7) : atomKernel7_0 j = kernel0Box (atomPoints j) 7 := by
  fin_cases j <;> decide +kernel
lemma atomKernel7_0_contains (j : Fin 7) : (atomKernel7_0 j).Contains
    (complexTransformedFactor 7 1 0 ((j.val:ℝ)/6)) := by
  rw [atomKernel7_0_eq]
  have hh := kernel0Box_contains (atomPoints_contains j) (m:=7) (by decide)
  have h0 := transformed_factor_zero_contains hh
  simpa only [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_ofNat,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using h0
lemma atomKernel19_0_eq (j : Fin 7) : atomKernel19_0 j = kernel0Box (atomPoints j) 19 := by
  fin_cases j <;> decide +kernel
lemma atomKernel19_0_contains (j : Fin 7) : (atomKernel19_0 j).Contains
    (complexTransformedFactor 19 1 0 ((j.val:ℝ)/6)) := by
  rw [atomKernel19_0_eq]
  have hh := kernel0Box_contains (atomPoints_contains j) (m:=19) (by decide)
  have h0 := transformed_factor_zero_contains hh
  simpa only [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_ofNat,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using h0
lemma atomKernel21_0_eq (j : Fin 7) : atomKernel21_0 j = kernel0Box (atomPoints j) 21 := by
  fin_cases j <;> decide +kernel
lemma atomKernel21_0_contains (j : Fin 7) : (atomKernel21_0 j).Contains
    (complexTransformedFactor 21 1 0 ((j.val:ℝ)/6)) := by
  rw [atomKernel21_0_eq]
  have hh := kernel0Box_contains (atomPoints_contains j) (m:=21) (by decide)
  have h0 := transformed_factor_zero_contains hh
  simpa only [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_ofNat,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using h0
lemma atomKernel28_0_eq (j : Fin 7) : atomKernel28_0 j = kernel0Box (atomPoints j) 28 := by
  fin_cases j <;> decide +kernel
lemma atomKernel28_0_contains (j : Fin 7) : (atomKernel28_0 j).Contains
    (complexTransformedFactor 28 1 0 ((j.val:ℝ)/6)) := by
  rw [atomKernel28_0_eq]
  have hh := kernel0Box_contains (atomPoints_contains j) (m:=28) (by decide)
  have h0 := transformed_factor_zero_contains hh
  simpa only [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_ofNat,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using h0
end SharpPlanar.CachedData

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_TableMomentsBase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Certified quadrature and atomic bounds for the Gaussian moments -/

namespace SharpPlanar
open IntegerIntervals IntegerBasis IntegerGrid Numerical
open scoped BigOperators

lemma tableMoment_error (a : Bool) {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 100) (ell : ℕ) :
    ‖tableMomentIntegral a m ell-tableMomentRule a m ell‖ < 1/10^22 :=
  transformedMoment_rule_error_g _ _ (table_range_mass_g a) hm0 hm1 (by norm_num) ell

lemma table_kernel_zero_contains {box : CBox} {t : ℝ} {m : ℕ}
    (ha : box.Contains ((lambda t * Complex.exp (Complex.I*Real.pi*z t*m))*1)) :
    box.Contains (complexTransformedFactor m 1 0 t) := by
  exact transformed_factor_zero_contains (by simpa only [mul_one] using ha)
lemma table_kernel_one_contains {box : CBox} {t : ℝ} {m : ℕ}
    (ha : box.Contains ((lambda t * Complex.exp (Complex.I*Real.pi*z t*m))*(Complex.I*Real.pi*z t))) :
    box.Contains (complexTransformedFactor m 1 1 t) := by
  simpa only [complexTransformedFactor,complexZ_ofReal_g,complexLambda_ofReal_g,pow_one,
    Nat.factorial_one,Nat.cast_one,div_one,Complex.ofReal_one,mul_one,Complex.ofReal_natCast] using ha

lemma tableAtomBox_contains (a : Bool) {kernel : Fin 7 → CBox} {m : ℝ} {ell : ℕ}
    (hk : ∀ j, (kernel j).Contains (complexTransformedFactor m 1 ell ((j.val:ℝ)/6))) :
    (tableAtomBox a kernel).Contains (tableMomentAtom a m ell) := by
  have hh := finSum_contains (fun j : Fin 7 => CBox.contains_mul_g
    (CBox.contains_scale_g (coefficientBox_contains_g j.val) (if j.val=0 then 1 else 2) 1 (by norm_num)) (hk j))
  have hs := CBox.contains_scale_g hh (if a then 17 else -13) 1000 (by norm_num)
  change (tableAtomBox a kernel).Contains _ at hs
  convert hs using 1
  all_goals try with_reducible_and_instances rfl
  cases a <;> simp [tableMomentAtom,tableConstant]


lemma tableMomentK_contains {a : Bool} {m : ℝ} {ell : ℕ} {ab rb : CBox}
    (ha : ab.Contains (tableMomentAtom a m ell))
    (hr : rb.Contains (tableMomentRule a m ell)) (hm0 : 0 ≤ m) (hm1 : m ≤ 100) :
    (inflate (ab.add rb).re).Contains (tableMomentK a m ell) := by
  apply inflate_contains_g (CBox.contains_add_g ha hr).1
  unfold tableMomentK
  have he := (Complex.abs_re_le_norm (tableMomentIntegral a m ell-tableMomentRule a m ell)).trans_lt
    (tableMoment_error a hm0 hm1 ell)
  simpa only [Complex.add_re,Complex.sub_re,add_sub_add_left_eq_sub] using he
end SharpPlanar

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_TableRuleBridge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Interval bounds for the transformed Gaussian quadrature rule -/

namespace SharpPlanar
open IntegerIntervals IntegerBasis IntegerGrid Numerical
lemma tableRule_contains_bridge (a : Bool) (m : ℕ) (b : Bool)
    {c k : Fin 6 → Fin 16 → Fin 16 → CBox}
    (hc : ∀ j i v, (c j i v).Contains ((fejerWeight (16*i.val+v.val):ℂ)*
      tableDensity a j.val (quadraturePoint j.val (16*i.val+v.val))))
    (hk : ∀ j i v, (k j i v).Contains
      (lambda (quadraturePoint j.val (16*i.val+v.val))*
      Complex.exp (Complex.I*Real.pi*z (quadraturePoint j.val (16*i.val+v.val))*m)*
      (if b then Complex.I*Real.pi*z (quadraturePoint j.val (16*i.val+v.val)) else 1))) :
    (cachedMomentRuleBox c k).Contains (tableMomentRule a m (if b then 1 else 0)) := by
  apply cached_density_rule_contains_g hc
  intro j i v
  cases b
  · exact table_kernel_zero_contains (hk j i v)
  · exact table_kernel_one_contains (hk j i v)
end SharpPlanar

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_ResidualBase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Residuals of the cardinal interpolation equations

The finite coefficient families have small residuals in the exact interpolation equations.
-/

namespace SharpPlanar
open Numerical IntegerIntervals
lemma tableResidual_value (a : Bool) (n : Node) :
    tableResidual a (n,false)=(tableC a n.val:ℝ)+tableMomentK (!a) n.val 0/(Q n.val) := by
  rw [tableResidual_apply_g]
  simp only [transformedJets,Bool.false_eq_true,ite_false, if_false,and_false,tableMomentK_eq_g,
    Nat.factorial_zero,Nat.cast_one,div_one,neg_div,sub_neg_eq_add,add_zero]
lemma RBox.abs_lt {a : RBox} {x : ℝ} {u v : ℤ} (hx : a.Contains x)
    (hv : 0<v) (hc : a.bound*v<precision*u) : |x|<(u:ℝ)/v := by
  have h1 := RBox.abs_bound_g hx
  have hv' : (0:ℝ)<v := by exact_mod_cast hv
  have h2 : (a.bound:ℝ)*v < (precision:ℝ)*u := by exact_mod_cast hc
  apply (mul_lt_mul_iff_right₀ precision_pos_g).mp
  rw [← mul_div_assoc]
  apply (lt_div_iff₀ hv').mpr
  exact (mul_le_mul_of_nonneg_right h1 hv'.le).trans_lt h2
end SharpPlanar

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual12
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.Residual12
open IntegerIntervals IntegerBasis Numerical CachedData
lemma contains0_0 : box0_0.Contains (tableResidual false (node,false)) := by
  rw [tableResidual_value]
  have hv := RBox.contains_rat_g (3646952) 10000000000 (by norm_num)
  have hq := qiBox_contains_g 12 (by norm_num [residues])
  have hh := RBox.contains_add_g hv (RBox.contains_mul_g tm1_12_0.KContains_g hq)
  convert hh using 1 <;> first | (with_reducible_and_instances rfl) | (norm_num [box0_0,node,tableC,tableD,tableRaw,div_eq_mul_inv,sub_eq_add_neg])
lemma bound0_0 : |tableResidual false (node,false)| < (1:ℝ)/10^9 := by
  simpa only [Int.cast_one,Int.cast_pow,Int.cast_ofNat] using RBox.abs_lt (u := 1) contains0_0 (by norm_num : (0:ℤ)<10^9) (by decide +kernel)
end SharpPlanar.Residual12

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_TableMoments19
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid Numerical

namespace tm1_19_0
lemma c0_0 : chunk 0 0 = s0_0 := by decide +kernel
lemma c0_1 : chunk 0 1 = s0_1 := by decide +kernel
lemma c0_2 : chunk 0 2 = s0_2 := by decide +kernel
lemma c0_3 : chunk 0 3 = s0_3 := by decide +kernel
lemma c0_4 : chunk 0 4 = s0_4 := by decide +kernel
lemma c0_5 : chunk 0 5 = s0_5 := by decide +kernel
lemma c0_6 : chunk 0 6 = s0_6 := by decide +kernel
lemma c0_7 : chunk 0 7 = s0_7 := by decide +kernel
lemma c0_8 : chunk 0 8 = s0_8 := by decide +kernel
lemma c0_9 : chunk 0 9 = s0_9 := by decide +kernel
lemma c0_10 : chunk 0 10 = s0_10 := by decide +kernel
lemma c0_11 : chunk 0 11 = s0_11 := by decide +kernel
lemma c0_12 : chunk 0 12 = s0_12 := by decide +kernel
lemma c0_13 : chunk 0 13 = s0_13 := by decide +kernel
lemma c0_14 : chunk 0 14 = s0_14 := by decide +kernel
lemma c0_15 : chunk 0 15 = s0_15 := by decide +kernel
lemma s0_eq (i : Fin 16) : chunk 0 i = s0 i := by
  fin_cases i
  · exact c0_0
  · exact c0_1
  · exact c0_2
  · exact c0_3
  · exact c0_4
  · exact c0_5
  · exact c0_6
  · exact c0_7
  · exact c0_8
  · exact c0_9
  · exact c0_10
  · exact c0_11
  · exact c0_12
  · exact c0_13
  · exact c0_14
  · exact c0_15
lemma c1_0 : chunk 1 0 = s1_0 := by decide +kernel
lemma c1_1 : chunk 1 1 = s1_1 := by decide +kernel
lemma c1_2 : chunk 1 2 = s1_2 := by decide +kernel
lemma c1_3 : chunk 1 3 = s1_3 := by decide +kernel
lemma c1_4 : chunk 1 4 = s1_4 := by decide +kernel
lemma c1_5 : chunk 1 5 = s1_5 := by decide +kernel
lemma c1_6 : chunk 1 6 = s1_6 := by decide +kernel
lemma c1_7 : chunk 1 7 = s1_7 := by decide +kernel
lemma c1_8 : chunk 1 8 = s1_8 := by decide +kernel
lemma c1_9 : chunk 1 9 = s1_9 := by decide +kernel
lemma c1_10 : chunk 1 10 = s1_10 := by decide +kernel
lemma c1_11 : chunk 1 11 = s1_11 := by decide +kernel
lemma c1_12 : chunk 1 12 = s1_12 := by decide +kernel
lemma c1_13 : chunk 1 13 = s1_13 := by decide +kernel
lemma c1_14 : chunk 1 14 = s1_14 := by decide +kernel
lemma c1_15 : chunk 1 15 = s1_15 := by decide +kernel
lemma s1_eq (i : Fin 16) : chunk 1 i = s1 i := by
  fin_cases i
  · exact c1_0
  · exact c1_1
  · exact c1_2
  · exact c1_3
  · exact c1_4
  · exact c1_5
  · exact c1_6
  · exact c1_7
  · exact c1_8
  · exact c1_9
  · exact c1_10
  · exact c1_11
  · exact c1_12
  · exact c1_13
  · exact c1_14
  · exact c1_15
lemma c2_0 : chunk 2 0 = s2_0 := by decide +kernel
lemma c2_1 : chunk 2 1 = s2_1 := by decide +kernel
lemma c2_2 : chunk 2 2 = s2_2 := by decide +kernel
lemma c2_3 : chunk 2 3 = s2_3 := by decide +kernel
lemma c2_4 : chunk 2 4 = s2_4 := by decide +kernel
lemma c2_5 : chunk 2 5 = s2_5 := by decide +kernel
lemma c2_6 : chunk 2 6 = s2_6 := by decide +kernel
lemma c2_7 : chunk 2 7 = s2_7 := by decide +kernel
lemma c2_8 : chunk 2 8 = s2_8 := by decide +kernel
lemma c2_9 : chunk 2 9 = s2_9 := by decide +kernel
lemma c2_10 : chunk 2 10 = s2_10 := by decide +kernel
lemma c2_11 : chunk 2 11 = s2_11 := by decide +kernel
lemma c2_12 : chunk 2 12 = s2_12 := by decide +kernel
lemma c2_13 : chunk 2 13 = s2_13 := by decide +kernel
lemma c2_14 : chunk 2 14 = s2_14 := by decide +kernel
lemma c2_15 : chunk 2 15 = s2_15 := by decide +kernel
lemma s2_eq (i : Fin 16) : chunk 2 i = s2 i := by
  fin_cases i
  · exact c2_0
  · exact c2_1
  · exact c2_2
  · exact c2_3
  · exact c2_4
  · exact c2_5
  · exact c2_6
  · exact c2_7
  · exact c2_8
  · exact c2_9
  · exact c2_10
  · exact c2_11
  · exact c2_12
  · exact c2_13
  · exact c2_14
  · exact c2_15
lemma c3_0 : chunk 3 0 = s3_0 := by decide +kernel
lemma c3_1 : chunk 3 1 = s3_1 := by decide +kernel
lemma c3_2 : chunk 3 2 = s3_2 := by decide +kernel
lemma c3_3 : chunk 3 3 = s3_3 := by decide +kernel
lemma c3_4 : chunk 3 4 = s3_4 := by decide +kernel
lemma c3_5 : chunk 3 5 = s3_5 := by decide +kernel
lemma c3_6 : chunk 3 6 = s3_6 := by decide +kernel
lemma c3_7 : chunk 3 7 = s3_7 := by decide +kernel
lemma c3_8 : chunk 3 8 = s3_8 := by decide +kernel
lemma c3_9 : chunk 3 9 = s3_9 := by decide +kernel
lemma c3_10 : chunk 3 10 = s3_10 := by decide +kernel
lemma c3_11 : chunk 3 11 = s3_11 := by decide +kernel
lemma c3_12 : chunk 3 12 = s3_12 := by decide +kernel
lemma c3_13 : chunk 3 13 = s3_13 := by decide +kernel
lemma c3_14 : chunk 3 14 = s3_14 := by decide +kernel
lemma c3_15 : chunk 3 15 = s3_15 := by decide +kernel
lemma s3_eq (i : Fin 16) : chunk 3 i = s3 i := by
  fin_cases i
  · exact c3_0
  · exact c3_1
  · exact c3_2
  · exact c3_3
  · exact c3_4
  · exact c3_5
  · exact c3_6
  · exact c3_7
  · exact c3_8
  · exact c3_9
  · exact c3_10
  · exact c3_11
  · exact c3_12
  · exact c3_13
  · exact c3_14
  · exact c3_15
lemma c4_0 : chunk 4 0 = s4_0 := by decide +kernel
lemma c4_1 : chunk 4 1 = s4_1 := by decide +kernel
lemma c4_2 : chunk 4 2 = s4_2 := by decide +kernel
lemma c4_3 : chunk 4 3 = s4_3 := by decide +kernel
lemma c4_4 : chunk 4 4 = s4_4 := by decide +kernel
lemma c4_5 : chunk 4 5 = s4_5 := by decide +kernel
lemma c4_6 : chunk 4 6 = s4_6 := by decide +kernel
lemma c4_7 : chunk 4 7 = s4_7 := by decide +kernel
lemma c4_8 : chunk 4 8 = s4_8 := by decide +kernel
lemma c4_9 : chunk 4 9 = s4_9 := by decide +kernel
lemma c4_10 : chunk 4 10 = s4_10 := by decide +kernel
lemma c4_11 : chunk 4 11 = s4_11 := by decide +kernel
lemma c4_12 : chunk 4 12 = s4_12 := by decide +kernel
lemma c4_13 : chunk 4 13 = s4_13 := by decide +kernel
lemma c4_14 : chunk 4 14 = s4_14 := by decide +kernel
lemma c4_15 : chunk 4 15 = s4_15 := by decide +kernel
lemma s4_eq (i : Fin 16) : chunk 4 i = s4 i := by
  fin_cases i
  · exact c4_0
  · exact c4_1
  · exact c4_2
  · exact c4_3
  · exact c4_4
  · exact c4_5
  · exact c4_6
  · exact c4_7
  · exact c4_8
  · exact c4_9
  · exact c4_10
  · exact c4_11
  · exact c4_12
  · exact c4_13
  · exact c4_14
  · exact c4_15
lemma c5_0 : chunk 5 0 = s5_0 := by decide +kernel
lemma c5_1 : chunk 5 1 = s5_1 := by decide +kernel
lemma c5_2 : chunk 5 2 = s5_2 := by decide +kernel
lemma c5_3 : chunk 5 3 = s5_3 := by decide +kernel
lemma c5_4 : chunk 5 4 = s5_4 := by decide +kernel
lemma c5_5 : chunk 5 5 = s5_5 := by decide +kernel
lemma c5_6 : chunk 5 6 = s5_6 := by decide +kernel
lemma c5_7 : chunk 5 7 = s5_7 := by decide +kernel
lemma c5_8 : chunk 5 8 = s5_8 := by decide +kernel
lemma c5_9 : chunk 5 9 = s5_9 := by decide +kernel
lemma c5_10 : chunk 5 10 = s5_10 := by decide +kernel
lemma c5_11 : chunk 5 11 = s5_11 := by decide +kernel
lemma c5_12 : chunk 5 12 = s5_12 := by decide +kernel
lemma c5_13 : chunk 5 13 = s5_13 := by decide +kernel
lemma c5_14 : chunk 5 14 = s5_14 := by decide +kernel
lemma c5_15 : chunk 5 15 = s5_15 := by decide +kernel
lemma s5_eq (i : Fin 16) : chunk 5 i = s5 i := by
  fin_cases i
  · exact c5_0
  · exact c5_1
  · exact c5_2
  · exact c5_3
  · exact c5_4
  · exact c5_5
  · exact c5_6
  · exact c5_7
  · exact c5_8
  · exact c5_9
  · exact c5_10
  · exact c5_11
  · exact c5_12
  · exact c5_13
  · exact c5_14
  · exact c5_15
lemma sums_eq (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  fin_cases j
  · exact s0_eq i
  · exact s1_eq i
  · exact s2_eq i
  · exact s3_eq i
  · exact s4_eq i
  · exact s5_eq i
lemma checked : cachedMomentRuleBox density1 kernel19_0 = ans := by
  change (finSum (fun j => (finSum (fun i => chunk j i)).scale 1 6)) = ans
  simp_rw [sums_eq]
  decide +kernel
lemma contains : ans.Contains (tableMomentRule true 19 0) := by
  rw [← checked]
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Bool.false_eq_true,ite_false, if_false,ite_true, if_true] using @tableRule_contains_bridge true 19 false density1 kernel19_0
    density1_contains_g kernel19_0_contains_g
lemma atomChecked : tableAtomBox true atomKernel19_0 = atomAnswer := by decide +kernel
lemma atomContains : atomAnswer.Contains (tableMomentAtom true 19 0) := by
  rw [← atomChecked]
  exact tableAtomBox_contains true atomKernel19_0_contains
lemma realChecked : inflate (atomAnswer.add ans).re = realAnswer := by decide +kernel
lemma KContains : realAnswer.Contains (tableMomentK true 19 0) := by
  rw [← realChecked]
  exact tableMomentK_contains atomContains contains (by norm_num) (by norm_num)
end tm1_19_0

end SharpPlanar.CachedData

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual19
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.Residual19
open IntegerIntervals IntegerBasis Numerical CachedData
lemma contains0_0 : box0_0.Contains (tableResidual false (node,false)) := by
  rw [tableResidual_value]
  have hv := RBox.contains_rat_g (54905) 10000000000 (by norm_num)
  have hq := qiBox_contains_g 19 (by norm_num [residues])
  have hh := RBox.contains_add_g hv (RBox.contains_mul_g tm1_19_0.KContains hq)
  convert hh using 1 <;> first | (with_reducible_and_instances rfl) | (norm_num [box0_0,node,tableC,tableD,tableRaw,div_eq_mul_inv,sub_eq_add_neg])
lemma bound0_0 : |tableResidual false (node,false)| < (1:ℝ)/10^9 := by
  simpa only [Int.cast_one,Int.cast_pow,Int.cast_ofNat] using RBox.abs_lt (u := 1) contains0_0 (by norm_num : (0:ℤ)<10^9) (by decide +kernel)
end SharpPlanar.Residual19

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_TableMoments21
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid Numerical

namespace tm1_21_0
lemma checked : cachedMomentRuleBox density1 kernel21_0 = ans := by
  change (finSum (fun j => (finSum (fun i => chunk j i)).scale 1 6)) = ans
  simp_rw [sums_eq_g]
  decide +kernel
lemma contains : ans.Contains (tableMomentRule true 21 0) := by
  rw [← checked]
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Bool.false_eq_true,ite_false, if_false,ite_true, if_true] using @tableRule_contains_bridge true 21 false density1 kernel21_0
    density1_contains_g kernel21_0_contains_g
lemma atomChecked : tableAtomBox true atomKernel21_0 = atomAnswer := by decide +kernel
lemma atomContains : atomAnswer.Contains (tableMomentAtom true 21 0) := by
  rw [← atomChecked]
  exact tableAtomBox_contains true atomKernel21_0_contains
lemma realChecked : inflate (atomAnswer.add ans).re = realAnswer := by decide +kernel
lemma KContains : realAnswer.Contains (tableMomentK true 21 0) := by
  rw [← realChecked]
  exact tableMomentK_contains atomContains contains (by norm_num) (by norm_num)
end tm1_21_0

end SharpPlanar.CachedData

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual21
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.Residual21
open IntegerIntervals IntegerBasis Numerical CachedData
lemma contains0_0 : box0_0.Contains (tableResidual false (node,false)) := by
  rw [tableResidual_value]
  have hv := RBox.contains_rat_g (-210208) 10000000000 (by norm_num)
  have hq := qiBox_contains_g 21 (by norm_num [residues])
  have hh := RBox.contains_add_g hv (RBox.contains_mul_g tm1_21_0.KContains hq)
  convert hh using 1 <;> first | (with_reducible_and_instances rfl) | (norm_num [box0_0,node,tableC,tableD,tableRaw,div_eq_mul_inv,sub_eq_add_neg])
lemma bound0_0 : |tableResidual false (node,false)| < (1:ℝ)/10^9 := by
  simpa only [Int.cast_one,Int.cast_pow,Int.cast_ofNat] using RBox.abs_lt (u := 1) contains0_0 (by norm_num : (0:ℤ)<10^9) (by decide +kernel)
end SharpPlanar.Residual21

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_TableMoments28
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid Numerical

namespace tm1_28_0
lemma checked : cachedMomentRuleBox density1 kernel28_0 = ans := by
  change (finSum (fun j => (finSum (fun i => chunk j i)).scale 1 6)) = ans
  simp_rw [sums_eq_g]
  decide +kernel
lemma contains : ans.Contains (tableMomentRule true 28 0) := by
  rw [← checked]
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Bool.false_eq_true,ite_false, if_false,ite_true, if_true] using @tableRule_contains_bridge true 28 false density1 kernel28_0
    density1_contains_g kernel28_0_contains_g
lemma atomChecked : tableAtomBox true atomKernel28_0 = atomAnswer := by decide +kernel
lemma atomContains : atomAnswer.Contains (tableMomentAtom true 28 0) := by
  rw [← atomChecked]
  exact tableAtomBox_contains true atomKernel28_0_contains
lemma realChecked : inflate (atomAnswer.add ans).re = realAnswer := by decide +kernel
lemma KContains : realAnswer.Contains (tableMomentK true 28 0) := by
  rw [← realChecked]
  exact tableMomentK_contains atomContains contains (by norm_num) (by norm_num)
end tm1_28_0

end SharpPlanar.CachedData

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual28
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.Residual28
open IntegerIntervals IntegerBasis Numerical CachedData
lemma contains0_0 : box0_0.Contains (tableResidual false (node,false)) := by
  rw [tableResidual_value]
  have hv := RBox.contains_rat_g (-472882) 10000000000 (by norm_num)
  have hq := qiBox_contains_g 28 (by norm_num [residues])
  have hh := RBox.contains_add_g hv (RBox.contains_mul_g tm1_28_0.KContains hq)
  convert hh using 1 <;> first | (with_reducible_and_instances rfl) | (norm_num [box0_0,node,tableC,tableD,tableRaw,div_eq_mul_inv,sub_eq_add_neg])
lemma bound0_0 : |tableResidual false (node,false)| < (1:ℝ)/10^9 := by
  simpa only [Int.cast_one,Int.cast_pow,Int.cast_ofNat] using RBox.abs_lt (u := 1) contains0_0 (by norm_num : (0:ℤ)<10^9) (by decide +kernel)
end SharpPlanar.Residual28

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_TableMoments7
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid Numerical

namespace tm1_7_0
lemma checked : cachedMomentRuleBox density1 kernel7_0 = ans := by
  change (finSum (fun j => (finSum (fun i => chunk j i)).scale 1 6)) = ans
  simp_rw [sums_eq_g]
  decide +kernel
lemma contains : ans.Contains (tableMomentRule true 7 0) := by
  rw [← checked]
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Bool.false_eq_true,ite_false, if_false,ite_true, if_true] using @tableRule_contains_bridge true 7 false density1 kernel7_0
    density1_contains_g kernel7_0_contains_g
lemma atomChecked : tableAtomBox true atomKernel7_0 = atomAnswer := by decide +kernel
lemma atomContains : atomAnswer.Contains (tableMomentAtom true 7 0) := by
  rw [← atomChecked]
  exact tableAtomBox_contains true atomKernel7_0_contains
lemma realChecked : inflate (atomAnswer.add ans).re = realAnswer := by decide +kernel
lemma KContains : realAnswer.Contains (tableMomentK true 7 0) := by
  rw [← realChecked]
  exact tableMomentK_contains atomContains contains (by norm_num) (by norm_num)
end tm1_7_0

end SharpPlanar.CachedData

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual7
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.Residual7
open IntegerIntervals IntegerBasis Numerical CachedData
lemma contains0_0 : box0_0.Contains (tableResidual false (node,false)) := by
  rw [tableResidual_value]
  have hv := RBox.contains_rat_g (-1358193) 10000000000 (by norm_num)
  have hq := qiBox_contains_g 7 (by norm_num [residues])
  have hh := RBox.contains_add_g hv (RBox.contains_mul_g tm1_7_0.KContains hq)
  convert hh using 1 <;> first | (with_reducible_and_instances rfl) | (norm_num [box0_0,node,tableC,tableD,tableRaw,div_eq_mul_inv,sub_eq_add_neg])
lemma bound0_0 : |tableResidual false (node,false)| < (1:ℝ)/10^9 := by
  simpa only [Int.cast_one,Int.cast_pow,Int.cast_ofNat] using RBox.abs_lt (u := 1) contains0_0 (by norm_num : (0:ℤ)<10^9) (by decide +kernel)
end SharpPlanar.Residual7

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_ResidualFinite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar
open Numerical
open scoped BigOperators
lemma residual_finite_exterior_0_g_oai (i : Fin 48 × Fin 2) : |tableResidual false (exteriorIndex i)|<(1:ℝ)/10^9 := by
  rcases i with ⟨i,d⟩
  fin_cases i
  · fin_cases d
    · exact Residual7.bound0_0
    · exact Residual7.bound0_1_g
  · fin_cases d
    · exact Residual9.bound0_0_g
    · exact Residual9.bound0_1_g
  · fin_cases d
    · exact Residual12.bound0_0
    · exact Residual12.bound0_1_g
  · fin_cases d
    · exact Residual13.bound0_0_g
    · exact Residual13.bound0_1_g
  · fin_cases d
    · exact Residual15.bound0_0_g
    · exact Residual15.bound0_1_g
  · fin_cases d
    · exact Residual16.bound0_0_g
    · exact Residual16.bound0_1_g
  · fin_cases d
    · exact Residual19.bound0_0
    · exact Residual19.bound0_1_g
  · fin_cases d
    · exact Residual21.bound0_0
    · exact Residual21.bound0_1_g
  · fin_cases d
    · exact Residual24.bound0_0_g
    · exact Residual24.bound0_1_g
  · fin_cases d
    · exact Residual25.bound0_0_g
    · exact Residual25.bound0_1_g
  · fin_cases d
    · exact Residual27.bound0_0_g
    · exact Residual27.bound0_1_g
  · fin_cases d
    · exact Residual28.bound0_0
    · exact Residual28.bound0_1_g
  · fin_cases d
    · exact Residual31.bound0_0_g
    · exact Residual31.bound0_1_g
  · fin_cases d
    · exact Residual33.bound0_0_g
    · exact Residual33.bound0_1_g
  · fin_cases d
    · exact Residual36.bound0_0_g
    · exact Residual36.bound0_1_g
  · fin_cases d
    · exact Residual37.bound0_0_g
    · exact Residual37.bound0_1_g
  · fin_cases d
    · exact Residual39.bound0_0_g
    · exact Residual39.bound0_1_g
  · fin_cases d
    · exact Residual40.bound0_0_g
    · exact Residual40.bound0_1_g
  · fin_cases d
    · exact Residual43.bound0_0_g
    · exact Residual43.bound0_1_g
  · fin_cases d
    · exact Residual45.bound0_0_g
    · exact Residual45.bound0_1_g
  · fin_cases d
    · exact Residual48.bound0_0_g
    · exact Residual48.bound0_1_g
  · fin_cases d
    · exact Residual49.bound0_0_g
    · exact Residual49.bound0_1_g
  · fin_cases d
    · exact Residual51.bound0_0_g
    · exact Residual51.bound0_1_g
  · fin_cases d
    · exact Residual52.bound0_0_g
    · exact Residual52.bound0_1_g
  · fin_cases d
    · exact Residual55.bound0_0_g
    · exact Residual55.bound0_1_g
  · fin_cases d
    · exact Residual57.bound0_0_g
    · exact Residual57.bound0_1_g
  · fin_cases d
    · exact Residual60.bound0_0_g
    · exact Residual60.bound0_1_g
  · fin_cases d
    · exact Residual61.bound0_0_g
    · exact Residual61.bound0_1_g
  · fin_cases d
    · exact Residual63.bound0_0_g
    · exact Residual63.bound0_1_g
  · fin_cases d
    · exact Residual64.bound0_0_g
    · exact Residual64.bound0_1_g
  · fin_cases d
    · exact Residual67.bound0_0_g
    · exact Residual67.bound0_1_g
  · fin_cases d
    · exact Residual69.bound0_0_g
    · exact Residual69.bound0_1_g
  · fin_cases d
    · exact Residual72.bound0_0_g
    · exact Residual72.bound0_1_g
  · fin_cases d
    · exact Residual73.bound0_0_g
    · exact Residual73.bound0_1_g
  · fin_cases d
    · exact Residual75.bound0_0_g
    · exact Residual75.bound0_1_g
  · fin_cases d
    · exact Residual76.bound0_0_g
    · exact Residual76.bound0_1_g
  · fin_cases d
    · exact Residual79.bound0_0_g
    · exact Residual79.bound0_1_g
  · fin_cases d
    · exact Residual81.bound0_0_g
    · exact Residual81.bound0_1_g
  · fin_cases d
    · exact Residual84.bound0_0_g
    · exact Residual84.bound0_1_g
  · fin_cases d
    · exact Residual85.bound0_0_g
    · exact Residual85.bound0_1_g
  · fin_cases d
    · exact Residual87.bound0_0_g
    · exact Residual87.bound0_1_g
  · fin_cases d
    · exact Residual88.bound0_0_g
    · exact Residual88.bound0_1_g
  · fin_cases d
    · exact Residual91.bound0_0_g
    · exact Residual91.bound0_1_g
  · fin_cases d
    · exact Residual93.bound0_0_g
    · exact Residual93.bound0_1_g
  · fin_cases d
    · exact Residual96.bound0_0_g
    · exact Residual96.bound0_1_g
  · fin_cases d
    · exact Residual97.bound0_0_g
    · exact Residual97.bound0_1_g
  · fin_cases d
    · exact Residual99.bound0_0_g
    · exact Residual99.bound0_1_g
  · fin_cases d
    · exact Residual100.bound0_0_g
    · exact Residual100.bound0_1_g
end SharpPlanar

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.residual_finite_exterior_0_g_oai := @OAI.SharpPlanar.residual_finite_exterior_0_g_oai
