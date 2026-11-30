-- Prove2me | Theorems.hex_24.hex_b7.Thm_GlobalTheory_BK_frob_mem_R_of_mem_invE_A
-- name    : GlobalTheory.BK.frob_mem_R_of_mem_invE_A
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:05:50.1788+00:00
-- url     : https://prove2.me/theorems/24b70e30-8bd4-56c1-ad45-d7a58cd3439e
-- title:
--   BK: frob mem R of mem inv E A
-- statement:
--   The BK construction uses the frob mem R of mem inv E A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusMemRigidFunctionsOfMemInvertEisenstein.lean#L63-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusMemRigidFunctionsOfMemInvertEisenstein.lean#L63-L76

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_a4.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusMemRigidFunctionsOfMemInvertEisenstein
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK Filter Topology
open GlobalTheory GlobalTheory.BK

theorem GlobalTheory.BK.frob_mem_R_of_mem_invE_A : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] (l e : ℕ) [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] (k : ℝ), 1 / ((e : ℝ) * l) < k → ∀ f ∈ invE l e (A O K), frob K l f ∈ R O K l k := by sorry
