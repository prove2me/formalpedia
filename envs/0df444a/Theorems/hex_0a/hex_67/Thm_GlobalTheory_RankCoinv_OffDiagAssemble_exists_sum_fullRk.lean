-- Prove2me | Theorems.hex_0a.hex_67.Thm_GlobalTheory_RankCoinv_OffDiagAssemble_exists_sum_fullRk
-- name    : GlobalTheory.RankCoinv.OffDiagAssemble.exists_sum_fullRk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:52:59.030427+00:00
-- url     : https://prove2.me/theorems/0a674aad-66ae-5935-8db5-59f07725d552
-- title:
--   Off Diag Assemble: exists sum full Rk
-- statement:
--   The Off Diag Assemble construction uses the exists sum full Rk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankBoxSeparation.lean#L26-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankBoxSeparation.lean#L26-L50

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMemTwistSpan
import Definitions.hex_a9.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatBoxDecomposition
import Definitions.hex_84.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankBoxSeparation
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.RankCoinv GlobalTheory.RankCoinv.OffDiagAssemble
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.RankCoinv.OffDiagAssemble.exists_sum_fullRk {n d : ℕ} {ϖ : kˣ} (hϖ : GlobalTheory.SplitFlip.IsUnif ϖ) (Ψ : GlobalTheory.FullRankCoinv.fullRk k n d) :
    ∃ m₁ : ℕ, ∀ m ≥ m₁, ∃ (s : Finset (Matrix (Fin n) (Fin d) k))
      (g : Matrix (Fin n) (Fin d) k → GlobalTheory.FullRankCoinv.fullRk k n d),
      Ψ = ∑ c ∈ s, Ψ.1 c • g c ∧
      ∀ c ∈ s, g c = 0 ∨ (Ψ.1 c ≠ 0 ∧ (g c).1 = GlobalTheory.RankCoinv.boxFn ϖ c (fun _ => m)) := by sorry
