-- Prove2me | Theorems.hex_2d.hex_1f.Thm_GlobalTheory_T_mem_rigidFunctionsClosedDisc_of_adic_limit
-- name    : GlobalTheory.T.mem_rigidFunctionsClosedDisc_of_adic_limit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:17:44.635143+00:00
-- url     : https://prove2.me/theorems/2d1ffe46-867f-5d20-8928-8ee71ab880ef
-- title:
--   T: mem rigid Functions Closed Disc of adic limit
-- statement:
--   The T construction uses the mem rigid Functions Closed Disc of adic limit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemRigidFunctionsClosedDiscOfAdicLimitStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemRigidFunctionsClosedDiscOfAdicLimitStatement.lean#L7-L8

import Mathlib
import Definitions.hex_3e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRigidFunctionsClosedDiscOfAdicLimit
import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_69.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRigidFunctionsClosedDiscOfAdicLimitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK Filter Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mem_rigidFunctionsClosedDisc_of_adic_limit : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] (l : ℕ) (k : ℝ) (f : K⟦X⟧) (s : ℕ → K⟦X⟧), (∀ n, s n ∈ R O K l k) → (∀ n, (X : K⟦X⟧) ^ (n + 1) ∣ f - s n) → Tendsto (fun n => normR l k (s (n + 1) - s n)) atTop (𝓝 0) → f ∈ R O K l k := by sorry
