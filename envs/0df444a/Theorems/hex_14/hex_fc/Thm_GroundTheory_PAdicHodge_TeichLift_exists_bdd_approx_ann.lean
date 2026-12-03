-- Prove2me | Theorems.hex_14.hex_fc.Thm_GroundTheory_PAdicHodge_TeichLift_exists_bdd_approx_ann
-- name    : GroundTheory.PAdicHodge.TeichLift.exists_bdd_approx_ann
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T06:46:07.459206+00:00
-- url     : https://prove2.me/theorems/14fca584-b756-5ec5-ae9c-f80f059a81cb
-- title:
--   Teich Lift: exists bdd approx ann
-- statement:
--   The Teich Lift construction uses the exists bdd approx ann property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracAnnPt.lean#L78-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracAnnPt.lean#L78-L91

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

theorem GroundTheory.PAdicHodge.TeichLift.exists_bdd_approx_ann (x : T.Ann ρ0 σ0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (U : Γ) (hU : T.IsBddElt U), ∀ r : AnnRad ρ0 σ0,
      T.annNorm ρ0 σ0 r (x - T.coeAnn ⟨T.bddB U N, T.bddB_mem_Econ hU N ρ0⟩) < ε := by sorry
