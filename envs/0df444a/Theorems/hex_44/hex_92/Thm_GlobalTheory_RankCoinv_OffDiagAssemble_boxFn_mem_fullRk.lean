-- Prove2me | Theorems.hex_44.hex_92.Thm_GlobalTheory_RankCoinv_OffDiagAssemble_boxFn_mem_fullRk
-- name    : GlobalTheory.RankCoinv.OffDiagAssemble.boxFn_mem_fullRk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:51:58.756546+00:00
-- url     : https://prove2.me/theorems/44925161-0ebf-55c0-852e-5601456ac100
-- title:
--   Off Diag Assemble: box Fn mem full Rk
-- statement:
--   The Off Diag Assemble construction uses the box Fn mem full Rk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankBoxSeparation.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankBoxSeparation.lean#L16-L24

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

theorem GlobalTheory.RankCoinv.OffDiagAssemble.boxFn_mem_fullRk {n d : ℕ} (ϖ : kˣ) {Ψ : Matrix (Fin n) (Fin d) k → ℂ}
    (hΨ : Ψ ∈ GlobalTheory.FullRankCoinv.fullRk k n d) {c : Matrix (Fin n) (Fin d) k} {m : ℕ} (hc : Ψ c ≠ 0)
    (hval : ∀ X ∈ GlobalTheory.RankCoinv.box ϖ c (fun _ => m), Ψ X = Ψ c) :
    GlobalTheory.RankCoinv.boxFn ϖ c (fun _ => m) ∈ GlobalTheory.FullRankCoinv.fullRk k n d := by sorry
