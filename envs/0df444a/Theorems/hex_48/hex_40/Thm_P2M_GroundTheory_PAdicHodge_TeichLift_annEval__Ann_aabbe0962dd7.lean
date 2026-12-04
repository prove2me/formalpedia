-- Prove2me | Theorems.hex_48.hex_40.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_annEval__Ann_aabbe0962dd7
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_annEval__Ann_aabbe0962dd7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T06:46:02.002215+00:00
-- url     : https://prove2.me/theorems/4840b0e1-faf7-5fc6-a7c3-489cdfdbaec4
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift ann Eval  Ann aabbe0962dd7: P2 M Ground Theory PAdic Hodge Teich Lift ann Eval  Ann aabbe0962dd7
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift ann Eval  Ann aabbe0962dd7 construction uses the P2 M Ground Theory PAdic Hodge Teich Lift ann Eval  Ann aabbe0962dd7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracAnnPt.lean#L75-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracAnnPt.lean#L75-L76

import Mathlib
import Definitions.hex_77.hex_18.Def_GroundTheory_PAdicHodge_WAFracAnn
import Definitions.hex_62.hex_bd.Def_GroundTheory_PAdicHodge_ToUntiltFieldEqZeroIff
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)
variable (hr : T.ptRad ξ ∈ Set.Icc (σ0 : ℝ) ρ0)

theorem P2M_GroundTheory_PAdicHodge_TeichLift_annEval__Ann_aabbe0962dd7 : T.annEval hξ hr (T.ξAnn ξ) = 0 := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«annEval_ξAnn» := P2M_GroundTheory_PAdicHodge_TeichLift_annEval__Ann_aabbe0962dd7
