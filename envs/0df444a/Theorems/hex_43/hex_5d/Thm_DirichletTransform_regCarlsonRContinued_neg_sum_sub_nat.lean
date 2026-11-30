-- Prove2me | Theorems.hex_43.hex_5d.Thm_DirichletTransform_regCarlsonRContinued_neg_sum_sub_nat
-- name    : DirichletTransform.regCarlsonRContinued_neg_sum_sub_nat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:41:26.797982+00:00
-- url     : https://prove2.me/theorems/435dec37-36ee-52ec-8036-1217be48286c
-- title:
--   Dirichlet Transform: reg Carlson RContinued neg sum sub nat
-- statement:
--   If the complementary exponent is a nonpositive integer, Euler's
--   transformation reduces the function to a polynomial in reciprocal nodes times
--   complex powers. This is the second terminating case used in Section 8.5.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/IntegerParameters.lean#L148-L154
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/IntegerParameters.lean#L148-L154

module
public import Definitions.hex_26.hex_76.Def_Carlson_R_ZeroParameter
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_2d.hex_05.Def_Dirichlet_Average_ContinuedRelations
public import Definitions.hex_69.hex_cc.Def_Carlson_R_EulerTransform
public import Definitions.hex_09.hex_25.Def_Carlson_R_IntegerParameters
set_option autoImplicit true
@[expose] public section
open Complex Polynomial ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι] [Nonempty ι]
omit [Nonempty ι]

theorem DirichletTransform.regCarlsonRContinued_neg_sum_sub_nat (N : ℕ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain) :
    regCarlsonRContinued (-(∑ i, b i) - N) z hz b =
      (∏ i, z i ^ (-b i)) * regCarlsonR N (fun i => (z i)⁻¹) b := by sorry
