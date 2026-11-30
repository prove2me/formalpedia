-- Prove2me | Theorems.hex_0d.hex_2d.Thm_SYK_CLT_multiIndex_degree_two_cases
-- name    : SYK.CLT.multiIndex_degree_two_cases
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:10:55.899113+00:00
-- url     : https://prove2.me/theorems/0d2df19a-97ae-5a5c-92bb-4b1047ca4316
-- title:
--   CLT: multi Index degree two cases
-- statement:
--   A degree-two multi-index has either one doubled coordinate or two
--   distinct coordinates of degree one.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionSymmetry.lean#L247-L300
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionSymmetry.lean#L247-L300

module
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Definitions.hex_bc.hex_74.Def_SYK_CLT_Chaos_CliffordSignParity
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Definitions.hex_7b.hex_6f.Def_SYK_CLT_Chaos_PartitionSymmetry
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory
open scoped InnerProductSpace
open SYK.GaussianChaos
open SYK SYK.CLT

theorem SYK.CLT.multiIndex_degree_two_cases {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → ℕ) (hdegree : ∑ I, α I = 2) :
    (∃ I, α = Pi.single I 2) ∨
      (∃ I J, I ≠ J ∧ α = Pi.single I 1 + Pi.single J 1) := by sorry
