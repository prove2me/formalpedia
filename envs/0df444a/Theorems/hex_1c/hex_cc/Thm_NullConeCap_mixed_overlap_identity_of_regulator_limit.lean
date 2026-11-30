-- Prove2me | Theorems.hex_1c.hex_cc.Thm_NullConeCap_mixed_overlap_identity_of_regulator_limit
-- name    : NullConeCap.mixed_overlap_identity_of_regulator_limit
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T03:11:04.871263+00:00
-- url     : https://prove2.me/theorems/1ccc51ef-0294-5c5d-ae3c-427830412256
-- title:
--   Eq. (5.38) — Mixed-overlap identity from matched regulator limits
-- statement:
--   In one complex inner-product space, let the independently prepared regulated cap vectors converge in norm to $\psi$, and let the regulated columns for each fixed label $i$ converge in norm to $u_i$. Suppose the difference between the mixed overlap of the regulated column with the regulated direct cap and the self-overlap of that column tends to zero for each fixed label. Prove the exact overlap identity $\langle u_i,\psi\rangle=\langle u_i,u_i\rangle$ for every $i$. The mixed defect is measured in the original open-state normalization on both sides.
-- source:
--   Regulator limit criterion for Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, arXiv:2611.34924v1, Eqs. (5.31), (D.22), and Fig. 30 following Eq. (5.38). https://arxiv.org/html/2611.34924v1#S5.E38

import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Filter.AtTopBot.Finset

open Filter
open scoped InnerProductSpace Topology BigOperators

theorem NullConeCap.mixed_overlap_identity_of_regulator_limit
    {R ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {F : Filter R} [F.NeBot]
    (direct : R → H) (regulated : R → ι → H) (ψ : H) (column : ι → H)
    (direct_limit : Tendsto direct F (𝓝 ψ))
    (column_limit : ∀ i, Tendsto (fun r => regulated r i) F (𝓝 (column i)))
    (mixed_defect : ∀ i, Tendsto (fun r =>
      ⟪regulated r i, direct r⟫_ℂ - ⟪regulated r i, regulated r i⟫_ℂ) F (𝓝 0)) :
    ∀ i, ⟪column i, ψ⟫_ℂ = ⟪column i, column i⟫_ℂ := by sorry
