-- Prove2me | Theorems.hex_35.hex_8c.Thm_SYK_CLT_Setting_abs_partialMulti_Z_le
-- name    : SYK.CLT.Setting.abs_partialMulti_Z_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:32:55.904913+00:00
-- url     : https://prove2.me/theorems/358c9ba7-dbab-563f-9258-fae35b641d71
-- title:
--   Setting: abs partial Multi Z le
-- statement:
--   The Setting construction uses the abs partial Multi Z le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionHigherDerivatives.lean#L249-L258
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionHigherDerivatives.lean#L249-L258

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

theorem SYK.CLT.Setting.abs_partialMulti_Z_le {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) (α : InteractionIndex (S.N n) q → ℕ)
    (g : InteractionIndex (S.N n) q → ℝ) :
    |partialMulti α
        (fun x => S.Z β n (WithLp.toLp 2 x)) g| ≤
      (|β| * couplingScale (S.params n)) ^ (∑ I, α I) *
        S.Z β n (WithLp.toLp 2 g) := by sorry
