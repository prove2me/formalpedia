-- Prove2me | Theorems.hex_22.hex_cd.Thm_DirichletTransform_regCarlsonRContinued_neg_sum_sub_nat_int
-- name    : DirichletTransform.regCarlsonRContinued_neg_sum_sub_nat_int
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:46:59.844013+00:00
-- url     : https://prove2.me/theorems/22cdf336-8b08-42d5-bb13-e2d9606d652d
-- title:
--   Dirichlet Transform: reg Carlson RContinued neg sum sub nat int
-- statement:
--   For integral Dirichlet parameters the complementary terminating case is
--   explicitly rational in the nodes: integer powers times a polynomial in their
--   reciprocals. Negative and zero Dirichlet parameters are allowed.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/IntegerParameters.lean#L160-L165
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/IntegerParameters.lean#L160-L165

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

theorem DirichletTransform.regCarlsonRContinued_neg_sum_sub_nat_int (N : ℕ) (m : ι → ℤ)
    {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain) :
    regCarlsonRContinued (-(∑ i, (m i : ℂ)) - N) z hz (fun i => m i) =
      (∏ i, z i ^ (-m i)) * regCarlsonR N (fun i => (z i)⁻¹) (fun i => m i) := by sorry
