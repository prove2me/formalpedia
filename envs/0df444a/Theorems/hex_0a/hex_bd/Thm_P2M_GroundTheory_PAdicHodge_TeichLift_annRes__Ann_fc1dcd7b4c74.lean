-- Prove2me | Theorems.hex_0a.hex_bd.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_annRes__Ann_fc1dcd7b4c74
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_annRes__Ann_fc1dcd7b4c74
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T00:09:27.773533+00:00
-- url     : https://prove2.me/theorems/0abd53ce-b6c2-5cc7-9e0a-205a858e8fef
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift ann Res  Ann fc1dcd7b4c74: P2 M Ground Theory PAdic Hodge Teich Lift ann Res  Ann fc1dcd7b4c74
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift ann Res  Ann fc1dcd7b4c74 construction uses the P2 M Ground Theory PAdic Hodge Teich Lift ann Res  Ann fc1dcd7b4c74 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsFactorAnn.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsFactorAnn.lean#L19-L21

import Mathlib
import Definitions.hex_49.hex_4a.Def_GroundTheory_PAdicHodge_PtEvalPtProdEqZeroOfMem
import Definitions.hex_08.hex_0b.Def_GroundTheory_PAdicHodge_ExistsFactorAnn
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
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0} [CompleteSpace L] [IsAlgClosed L]

theorem P2M_GroundTheory_PAdicHodge_TeichLift_annRes__Ann_fc1dcd7b4c74 {ρ1 : Set.Ioo (0 : ℝ) 1} {σ1 : Set.Ioc (0 : ℝ) ρ1} (h : (ρ1 : ℝ) ≤ ρ0)
    (hs : (σ0 : ℝ) ≤ σ1) (ξ : T.int) : T.annRes h hs (T.ξAnn ξ) = T.ξAnn ξ := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«annRes_ξAnn» := P2M_GroundTheory_PAdicHodge_TeichLift_annRes__Ann_fc1dcd7b4c74
