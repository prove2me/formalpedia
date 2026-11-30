-- Prove2me | Theorems.hex_38.hex_0f.Thm_SYK_CLT_Setting_YGaussianLp_ae
-- name    : SYK.CLT.Setting.YGaussianLp_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:10:56.287119+00:00
-- url     : https://prove2.me/theorems/380f058c-edbc-5e8f-8aab-48f0d5536966
-- title:
--   Setting: YGaussian Lp ae
-- statement:
--   The Setting construction uses the YGaussian Lp ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionSymmetry.lean#L320-L328
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionSymmetry.lean#L320-L328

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

theorem SYK.CLT.Setting.YGaussianLp_ae {q : ℕ} (S : Setting q) (β : ℝ) (n : ℕ) :
    (S.YGaussianLp β n : (InteractionIndex (S.N n) q → ℝ) → ℝ) =ᵐ[
      gaussianCouplings (InteractionIndex (S.N n) q)]
      (fun g => S.Y β n (WithLp.toLp 2 g)) := by sorry
