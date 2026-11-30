-- Prove2me | Theorems.hex_39.hex_74.Thm_SYK_CLT_Setting_partialMulti_Z_exp_growth
-- name    : SYK.CLT.Setting.partialMulti_Z_exp_growth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:32:59.399829+00:00
-- url     : https://prove2.me/theorems/3974f1ee-7179-5d5b-be47-b45873982574
-- title:
--   Setting: partial Multi Z exp growth
-- statement:
--   The Setting construction uses the partial Multi Z exp growth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionHigherDerivatives.lean#L260-L283
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionHigherDerivatives.lean#L260-L283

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

theorem SYK.CLT.Setting.partialMulti_Z_exp_growth {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) (α : InteractionIndex (S.N n) q → ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : InteractionIndex (S.N n) q → ℝ,
      |partialMulti α
          (fun x => S.Z β n (WithLp.toLp 2 x)) g| ≤
        C * Real.exp (C * ‖WithLp.toLp 2 g‖) := by sorry
