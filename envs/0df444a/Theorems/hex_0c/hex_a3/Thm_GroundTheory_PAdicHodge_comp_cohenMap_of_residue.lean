-- Prove2me | Theorems.hex_0c.hex_a3.Thm_GroundTheory_PAdicHodge_comp_cohenMap_of_residue
-- name    : GroundTheory.PAdicHodge.comp_cohenMap_of_residue
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:11:41.944044+00:00
-- url     : https://prove2.me/theorems/0ca3fb60-a152-4003-af6b-b2167b52a066
-- title:
--   PAdic Hodge: comp cohen Map of residue
-- statement:
--   The PAdic Hodge construction uses the comp cohen Map of residue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaCohen.lean#L407-L413
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaCohen.lean#L407-L413

import Mathlib
import Definitions.hex_c3.hex_4b.Def_GroundTheory_PAdicHodge_PerfectoidField
import Definitions.hex_f0.hex_42.Def_GroundTheory_PAdicHodge_WittLift
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open IsLocalRing WittVector Ideal
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)] [CharZero K]
variable (p : ℕ) [hp : Fact p.Prime] [CharP (ResidueField (normInteger K)) p]
  [PerfectRing (ResidueField (normInteger K)) p]

theorem GroundTheory.PAdicHodge.comp_cohenMap_of_residue (σ : normInteger K →+* normInteger K) (a : ℕ)
    (hσ : ∀ x, residue (normInteger K) (σ x) = residue (normInteger K) x ^ p ^ a) :
    σ.comp (cohenMap K p) =
      (cohenMap K p).comp (WittVector.map (iterateFrobenius (ResidueField (normInteger K)) p a)) := by sorry
