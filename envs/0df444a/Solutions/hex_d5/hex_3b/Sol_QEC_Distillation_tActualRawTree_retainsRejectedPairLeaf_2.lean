-- Prove2me | solution 2 for QEC.Distillation.tActualRawTree_retainsRejectedPairLeaf
-- status  : ACCEPTED   (prove)
-- author  : @timmy
-- created : 2026-11-30T17:00:05.058642+00:00
-- url     : https://prove2.me/submissions/9b0838e9-cd56-4392-856e-37b185020167

import Definitions.hex_4e.hex_e4.Def_QEC_Distillation_FiveQubitT_Recurrence
import Definitions.hex_5b.hex_56.Def_QEC_Distillation_FifteenQubitH_Threshold
import Definitions.hex_e9.hex_e0.Def_QEC_Distillation_Universality_FiniteRegisterUniversality
import Definitions.hex_b8.hex_51.Def_QEC_Distillation_Universality_GeneratedUniversality
import Definitions.hex_d1.hex_62.Def_QEC_Distillation_Universality_IdealResourceUniversality
import Definitions.hex_ed.hex_ad.Def_QEC_Semantics_Core_OperatorTraceNorm
import Definitions.hex_6f.hex_86.Def_QEC_Semantics_Entropy_MatrixRelative
import Definitions.hex_56.hex_22.Def_QEC_Semantics_Channels_TraceNorm
import Definitions.hex_40.hex_45.Def_QEC_Semantics_Channels_ChoiKraus
import Definitions.hex_92.hex_50.Def_QEC_Semantics_Dynamics_ThermalEncoding
import Definitions.hex_d3.hex_77.Def_QEC_Distillation_MagicStateThreshold_Universality
set_option autoImplicit false
noncomputable section
universe u v
open QEC
open QEC.Distillation
open Semantics Semantics.Qubit
open Coding.PauliSymplectic
open OneQubitMagic
open GeneratedUniversality
open FiniteRegisterUniversality
open FiniteRegisterUniversality.FiniteRegisterCircuit
open scoped BigOperators Matrix.Norms.Elementwise
open AdaptiveIdealClifford PhaseInjection
open QEC.Distillation.BK05TSemanticSchedule

namespace QEC.Distillation.BK05TSemanticSchedule
private theorem replicate_false_append_cons (attempts : Nat) (history : List Bool) :
    List.replicate attempts false ++ false :: history =
      false :: List.replicate attempts false ++ history := by
  induction attempts with
  | zero => simp
  | succ attempts ih =>
      simp [List.replicate_succ, ih, List.cons_append]
end QEC.Distillation.BK05TSemanticSchedule

namespace QEC.Distillation.BK05TSemanticSchedule
private theorem tSupply_retainsAllRejected
    (t : DensityOperator QubitSpace) (pairAttempts : Nat) :
    ∀ (ledger : ResourceLedger BK05ResourceToken) (history : List Bool)
      (data : Operator QubitSpace),
      ∃ nextLedger nextData,
        BK05TSupplyOutcome.exhausted nextLedger
            (List.replicate pairAttempts false ++ history) nextData ∈
          tSupply t pairAttempts ledger history data ∧
        nextLedger.card = ledger.card + 2 * pairAttempts := by
  induction pairAttempts with
  | zero =>
      intro ledger history data
      refine ⟨ledger, data, ?_, ?_⟩
      · simp [tSupply]
      · omega
  | succ attempts ih =>
      intro ledger history data
      let nextLedger := ledger + ({.t, .t} : ResourceLedger BK05ResourceToken)
      obtain ⟨lastLedger, lastData, hlast, hcard⟩ :=
        ih nextLedger (false :: history) (tRejectedDataRaw data t)
      refine ⟨lastLedger, lastData, ?_, ?_⟩
      · rw [replicate_false_append_cons attempts history] at hlast
        simpa [tSupply, nextLedger, List.replicate_succ, List.cons_append] using hlast
      · dsimp [nextLedger] at hcard
        simp [Multiset.card_add] at hcard
        omega
end QEC.Distillation.BK05TSemanticSchedule

theorem solution (t : DensityOperator QubitSpace) (pairAttempts : Nat) (target : ZMod 12)
    (blocks : Nat) (rho : DensityOperator QubitSpace)
    (htarget : (0 : ZMod 12) ≠ target) (hblocks : 0 < blocks) :
    pairAttempts = 0 ∨
      (0 < pairAttempts →
        ∃ leaf ∈ tActualRawTree t pairAttempts target blocks rho,
          leaf.kind = .tPairExhausted ∧
          leaf.ledger.card = 2 * pairAttempts ∧
          List.replicate pairAttempts false = leaf.history ∧ false ∈ leaf.history) := by
  cases pairAttempts with
  | zero => exact Or.inl rfl
  | succ attempts =>
      right
      intro hpositive
      obtain ⟨lastLedger, lastData, hlast, hcard⟩ :=
        tSupply_retainsAllRejected t (attempts + 1) 0 [] rho.toOperator
      refine ⟨⟨.tPairExhausted, List.replicate (attempts + 1) false,
          lastLedger, lastData⟩, ?_, rfl, ?_, rfl, ?_⟩
      · have hremaining : 12 * blocks = (12 * blocks - 1) + 1 := by omega
        rw [tActualRawTree, hremaining, tRetry, if_neg htarget]
        apply List.mem_flatMap.2
        refine ⟨.exhausted lastLedger (List.replicate (attempts + 1) false)
          lastData, ?_, ?_⟩
        · simpa using hlast
        · simp
      · simpa using hcard
      · simpa using hpositive
