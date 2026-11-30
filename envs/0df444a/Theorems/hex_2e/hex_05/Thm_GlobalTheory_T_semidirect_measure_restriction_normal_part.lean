-- Prove2me | Theorems.hex_2e.hex_05.Thm_GlobalTheory_T_semidirect_measure_restriction_normal_part
-- name    : GlobalTheory.T.semidirect_measure_restriction_normal_part
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:32:55.368821+00:00
-- url     : https://prove2.me/theorems/2e052419-c3ae-5c5a-8d44-72a06e344f02
-- title:
--   T: semidirect measure restriction normal part
-- statement:
--   The T construction uses the semidirect measure restriction normal part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemidirectMeasureRestrictionNormalPartStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemidirectMeasureRestrictionNormalPartStatement.lean#L9-L10

import Mathlib
import Definitions.hex_23.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemidirectMeasureRestrictionNormalPart
import Mathlib
import Definitions.hex_26.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupMeas
import Definitions.hex_c6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemidirectMeasureRestrictionNormalPartStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Pointwise
open GlobalTheory.SupMeas
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.semidirect_measure_restriction_normal_part : ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (N Q : Subgroup G), IsClosed (N : Set G) → (∀ h ∈ Q ⊔ N, ∃ n ∈ N, ∃ q ∈ Q, n * q = h) → ∀ [Countable Q] (νN : Measure N), (∀ n : N, MeasurePreserving (· * n) νN νN) → ∀ A : Set N, supMeas N Q νN (Subgroup.inclusion (le_sup_right : N ≤ Q ⊔ N) '' A) = νN A := by sorry
