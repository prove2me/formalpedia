-- Prove2me | solution 1 for Auto.aux_standardBumpFinite_tendstoUniformly
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:05:09.518161+00:00
-- url     : https://prove2.me/submissions/7fc4aa4e-18f0-49d5-bdfa-94a47fb58cbc

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_40.hex_0e.Thm_Auto_aux_standardBumpFinite_succ_abs_le_majorant
public import Theorems.hex_a7.hex_e7.Thm_Auto_aux_standardBump_abs_le_majorant
public import Theorems.hex_c5.hex_c4.Thm_Auto_aux_standardBumpFinite_tendstoUniformlyOn
public import Theorems.hex_48.hex_4d.Thm_Auto_aux_standardBump_tail_lt

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution :
    TendstoUniformly (fun (n : ℕ) (x : ℝ) => standardBumpFinite n x)
      standardBump atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  let R : ℝ := max 1 (24 / ε)
  have hR : 0 ≤ R := by
    dsimp [R]
    exact le_trans zero_le_one (le_max_left _ _)
  have hlocal := aux_standardBumpFinite_tendstoUniformlyOn R hR
  rw [Metric.tendstoUniformlyOn_iff] at hlocal
  filter_upwards [hlocal ε hε, eventually_ge_atTop 1] with n hn hn1 x
  by_cases hx : x ∈ Set.Icc (-R) R
  · exact hn x hx
  · have hxabs : R < |x| := by
      by_contra h
      have habsle : |x| ≤ R := le_of_not_gt h
      apply hx
      exact ⟨(neg_le_neg habsle).trans (neg_abs_le x),
        (le_abs_self x).trans habsle⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn1
    subst n
    rw [Real.dist_eq]
    calc
      |standardBump x - standardBumpFinite (1 + k) x| ≤
          |standardBump x| + |standardBumpFinite (1 + k) x| := by
        simpa [add_comm] using
          (abs_sub_le (standardBump x) 0 (standardBumpFinite (1 + k) x))
      _ ≤ 12 * (1 + x ^ 2)⁻¹ + 12 * (1 + x ^ 2)⁻¹ :=
        add_le_add (aux_standardBump_abs_le_majorant x)
          (by simpa [add_comm] using aux_standardBumpFinite_succ_abs_le_majorant k x)
      _ = 24 * (1 + x ^ 2)⁻¹ := by ring
      _ < ε := by
        apply aux_standardBump_tail_lt ε x hε
        simpa [R] using hxabs
end Auto
