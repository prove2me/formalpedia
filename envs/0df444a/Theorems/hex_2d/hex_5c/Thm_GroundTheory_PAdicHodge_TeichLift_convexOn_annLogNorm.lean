-- Prove2me | Theorems.hex_2d.hex_5c.Thm_GroundTheory_PAdicHodge_TeichLift_convexOn_annLogNorm
-- name    : GroundTheory.PAdicHodge.TeichLift.convexOn_annLogNorm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:07:20.20648+00:00
-- url     : https://prove2.me/theorems/2d5c9605-71a3-5952-9311-39402dd589f2
-- title:
--   Teich Lift: convex On ann Log Norm
-- statement:
--   The Teich Lift construction uses the convex On ann Log Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/IsUnitAnnResOfMultEqZero.lean#L441-L468
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/IsUnitAnnResOfMultEqZero.lean#L441-L468

import Mathlib
import Definitions.hex_7f.hex_ab.Def_GroundTheory_PAdicHodge_WAFracAnnCris
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Definitions.hex_a9.hex_d7.Def_GroundTheory_PAdicHodge_IsUnitAnnResOfMultEqZero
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
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}

theorem GroundTheory.PAdicHodge.TeichLift.convexOn_annLogNorm (q : T.Ann ρ0 σ0) (hq : ∀ r, 0 < T.annNorm ρ0 σ0 r q) :
    ConvexOn ℝ (Set.Icc (Real.log σ0) (Real.log ρ0)) (T.annLogNorm q) := by sorry
