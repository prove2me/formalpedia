-- Prove2me | solution 1 for LowRankUnivariateSOS.factor_peeling_image_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T04:08:45.258801+00:00
-- url     : https://prove2.me/submissions/4686dcab-c7f4-49b6-8b55-2ae3e42015a2

import Definitions.hex_42.hex_7b.Def_LowRankUnivariateSOS_UnivariateAlgebraCore
import Definitions.hex_0f.hex_35.Def_LowRankUnivariateSOS_PeelingStep
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.List.Prime
import Mathlib.Data.Multiset.Filter
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Definitions.hex_eb.hex_57.Def_LowRankUnivariateSOS_UnivariateAlgebra
import Theorems.hex_d7.hex_87.Thm_LowRankUnivariateSOS_zero_fst
import Theorems.hex_8c.hex_a5.Thm_LowRankUnivariateSOS_zero_snd
import Theorems.hex_94.hex_d1.Thm_LowRankUnivariateSOS_scalePair_zero
import Theorems.hex_30.hex_8e.Thm_LowRankUnivariateSOS_sigma2_zero
import Theorems.hex_17.hex_12.Thm_LowRankUnivariateSOS_A_zero_left
import Theorems.hex_aa.hex_6b.Thm_LowRankUnivariateSOS_A_zero_right
import Theorems.hex_36.hex_f5.Thm_LowRankUnivariateSOS_factor_peeling_path
import Theorems.hex_d5.hex_39.Thm_LowRankUnivariateSOS_A_scalePair_left
import Theorems.hex_d5.hex_da.Thm_LowRankUnivariateSOS_A_self_eq_sigma2
import Theorems.hex_47.hex_55.Thm_LowRankUnivariateSOS_A_smul_right
import Theorems.hex_6f.hex_69.Thm_LowRankUnivariateSOS_dot_add_left
import Theorems.hex_ed.hex_9f.Thm_LowRankUnivariateSOS_dot_add_right
import Theorems.hex_d4.hex_f5.Thm_LowRankUnivariateSOS_dot_neg_left
import Theorems.hex_12.hex_03.Thm_LowRankUnivariateSOS_dot_neg_right
import Theorems.hex_f9.hex_a3.Thm_LowRankUnivariateSOS_dot_smul_left
import Theorems.hex_3b.hex_cb.Thm_LowRankUnivariateSOS_dot_smul_right
import Theorems.hex_8e.hex_e9.Thm_LowRankUnivariateSOS_dot_zero_left
import Theorems.hex_f1.hex_5a.Thm_LowRankUnivariateSOS_dot_zero_right
import Theorems.hex_12.hex_3c.Thm_LowRankUnivariateSOS_image_orthogonal_of_peeling_path
import Theorems.hex_06.hex_15.Thm_LowRankUnivariateSOS_image_orthogonal_self_of_focp
import Theorems.hex_af.hex_51.Thm_LowRankUnivariateSOS_perpPair_fst
import Theorems.hex_4c.hex_a5.Thm_LowRankUnivariateSOS_perpPair_snd
import Theorems.hex_7d.hex_f5.Thm_LowRankUnivariateSOS_scalePair_fst
import Theorems.hex_1a.hex_8e.Thm_LowRankUnivariateSOS_scalePair_snd
import Theorems.hex_48.hex_50.Thm_LowRankUnivariateSOS_sigma2_perpPair
import Theorems.hex_59.hex_fa.Thm_LowRankUnivariateSOS_sigma2_scalePair
import Theorems.hex_93.hex_c8.Thm_LowRankUnivariateSOS_sigma2_smul
import Theorems.hex_40.hex_f1.Thm_LowRankUnivariateSOS_smul_fst
import Theorems.hex_77.hex_86.Thm_LowRankUnivariateSOS_smul_snd
attribute [local simp] LowRankUnivariateSOS.A_scalePair_left
attribute [local simp] LowRankUnivariateSOS.A_self_eq_sigma2
attribute [local simp] LowRankUnivariateSOS.A_smul_right
attribute [local simp] LowRankUnivariateSOS.dot_add_left
attribute [local simp] LowRankUnivariateSOS.dot_add_right
attribute [local simp] LowRankUnivariateSOS.dot_neg_left
attribute [local simp] LowRankUnivariateSOS.dot_neg_right
attribute [local simp] LowRankUnivariateSOS.dot_smul_left
attribute [local simp] LowRankUnivariateSOS.dot_smul_right
attribute [local simp] LowRankUnivariateSOS.dot_zero_left
attribute [local simp] LowRankUnivariateSOS.dot_zero_right
attribute [local simp] LowRankUnivariateSOS.perpPair_fst
attribute [local simp] LowRankUnivariateSOS.perpPair_snd
attribute [local simp] LowRankUnivariateSOS.scalePair_fst
attribute [local simp] LowRankUnivariateSOS.scalePair_snd
attribute [local simp] LowRankUnivariateSOS.sigma2_perpPair
attribute [local simp] LowRankUnivariateSOS.sigma2_scalePair
attribute [local simp] LowRankUnivariateSOS.sigma2_smul
attribute [local simp] LowRankUnivariateSOS.smul_fst
attribute [local simp] LowRankUnivariateSOS.smul_snd


attribute [local simp] LowRankUnivariateSOS.zero_fst
attribute [local simp] LowRankUnivariateSOS.zero_snd
attribute [local simp] LowRankUnivariateSOS.scalePair_zero
attribute [local simp] LowRankUnivariateSOS.sigma2_zero
attribute [local simp] LowRankUnivariateSOS.A_zero_left
attribute [local simp] LowRankUnivariateSOS.A_zero_right

set_option autoImplicit true
noncomputable section
open LowRankUnivariateSOS
variable {B : DotForm}
namespace LowRankUnivariateSOS
theorem _root_.solution
    (p : Poly) (u : UPair)
    (hsocp : IsSOCP B p u)
    (data : ReducedFactorization u) (ha : data.a ≠ 0) :
    ∃ g : Poly, g ≠ 0 ∧ IsCoprime g (sigma2 data.u0) ∧
      ImageOrthogonalResidual B p (scalePair data.a data.u0) (scalePair g data.u0) := by
  have hstart : ImageOrthogonalResidual B p u u :=
    image_orthogonal_self_of_focp (B := B) hsocp.1
  rcases factor_peeling_path u data ha with ⟨g, hg, hcopg, hpath⟩
  have himg : ImageOrthogonalResidual B p u (scalePair g data.u0) :=
    image_orthogonal_of_peeling_path (B := B) hsocp hstart hpath
  refine ⟨g, hg, hcopg, ?_⟩
  simpa [data.eq_scale] using himg
end LowRankUnivariateSOS
