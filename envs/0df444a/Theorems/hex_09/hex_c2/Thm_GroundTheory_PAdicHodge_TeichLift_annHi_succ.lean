-- Prove2me | Theorems.hex_09.hex_c2.Thm_GroundTheory_PAdicHodge_TeichLift_annHi_succ
-- name    : GroundTheory.PAdicHodge.TeichLift.annHi_succ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T06:45:47.742157+00:00
-- url     : https://prove2.me/theorems/09c213f6-d662-5f3e-8858-8bc8d8f4c44f
-- title:
--   Teich Lift: ann Hi succ
-- statement:
--   The Teich Lift construction uses the ann Hi succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ToUntiltFieldEqZeroIff.lean#L236-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ToUntiltFieldEqZeroIff.lean#L236-L237

import Mathlib
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_62.hex_bd.Def_GroundTheory_PAdicHodge_ToUntiltFieldEqZeroIff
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
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} [CompleteSpace L]

theorem GroundTheory.PAdicHodge.TeichLift.annHi_succ (k : ℕ) : annHi ρ0 (k + 1) = annLo ρ0 k := by sorry
