-- Prove2me | Theorems.hex_27.hex_5a.Thm_GlobalTheory_T_hasSum_regroup_antitonePartitions_by_degree
-- name    : GlobalTheory.T.hasSum_regroup_antitonePartitions_by_degree
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:41:05.268278+00:00
-- url     : https://prove2.me/theorems/275a611e-55d0-5c6b-ad68-7a9aedb80745
-- title:
--   T: has Sum regroup antitone Partitions by degree
-- statement:
--   The T construction uses the has Sum regroup antitone Partitions by degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasSumRegroupAntitonePartitionsByDegreeStatement.lean#L5-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasSumRegroupAntitonePartitionsByDegreeStatement.lean#L5-L10

import Mathlib
import Definitions.hex_f6.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSumRegroupAntitonePartitionsByDegree
import Definitions.hex_07.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurEqJtDet
import Definitions.hex_78.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSumRegroupAntitonePartitionsByDegreeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hasSum_regroup_antitonePartitions_by_degree : ∀ {m : ℕ} (G : (Fin m → ℕ) → ℂ),
    (Summable fun l : {l : Fin m → ℕ // Antitone l} => ‖G l.1‖) →
    Summable (fun d => ‖∑ l ∈ GlobalTheory.JSW.antiParts m d, G l‖) ∧
    ∀ s, HasSum (fun d => ∑ l ∈ GlobalTheory.JSW.antiParts m d, G l) s →
      HasSum (fun l : {l : Fin m → ℕ // Antitone l} => G l.1) s := by sorry
