-- Prove2me | Theorems.hex_00.hex_8b.Thm_SYK_CLT_norm_interactionOperator
-- name    : SYK.CLT.norm_interactionOperator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:34:40.659579+00:00
-- url     : https://prove2.me/theorems/008bf57c-349f-548d-b905-f4b460f78988
-- title:
--   CLT: norm interaction Operator
-- statement:
--   The CLT construction uses the norm interaction Operator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionHigherDerivatives.lean#L143-L152
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionHigherDerivatives.lean#L143-L152

module
public import Definitions.hex_7b.hex_6f.Def_SYK_CLT_Chaos_PartitionSymmetry
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Definitions.hex_d9.hex_2b.Def_SYK_CLT_Chaos_PartitionDerivatives
public import Definitions.hex_e1.hex_1d.Def_SYK_CLT_Chaos_PartitionHigherDerivatives
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace
open SYK.GaussianChaos
open SYK SYK.CLT

theorem SYK.CLT.norm_interactionOperator
    {N q : ℕ} {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (M : MajoranaSystem N (Matrix d d ℂ)) (hq : Even q)
    (I : InteractionIndex N q) :
    ‖M.interactionOperator I‖ = 1 := by sorry
