-- Prove2me | Theorems.hex_23.hex_a5.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_toAnn
-- name    : GroundTheory.PAdicHodge.TeichLift.annNorm_toAnn
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T16:20:01.027221+00:00
-- url     : https://prove2.me/theorems/23a54f07-0bf1-5a1a-bb11-06418f4132ee
-- title:
--   Teich Lift: ann Norm to Ann
-- statement:
--   The Teich Lift construction uses the ann Norm to Ann property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracAnn.lean#L335-L339
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracAnn.lean#L335-L339

import Mathlib
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
import Definitions.hex_77.hex_18.Def_GroundTheory_PAdicHodge_WAFracAnn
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
open Laurent Filter Topology UniformSpace Uniformity
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  (ρ0 : Set.Ioo (0 : ℝ) 1) (σ0 : Set.Ioc (0 : ℝ) ρ0)
variable {ρ0 σ0}

theorem GroundTheory.PAdicHodge.TeichLift.annNorm_toAnn (r : AnnRad ρ0 σ0) (x : T.RobbaExt ρ0) :
    T.annNorm ρ0 σ0 r (T.toAnn ρ0 σ0 x) = T.extNorm ρ0 (annIoc r) x := by sorry
