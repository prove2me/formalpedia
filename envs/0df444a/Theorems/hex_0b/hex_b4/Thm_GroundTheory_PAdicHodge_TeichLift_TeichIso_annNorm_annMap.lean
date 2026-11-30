-- Prove2me | Theorems.hex_0b.hex_b4.Thm_GroundTheory_PAdicHodge_TeichLift_TeichIso_annNorm_annMap
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichIso.annNorm_annMap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T16:19:55.778938+00:00
-- url     : https://prove2.me/theorems/0bb4a825-bd6a-517e-b5a8-8a6d02d81c90
-- title:
--   Teich Iso: ann Norm ann Map
-- statement:
--   The Teich Iso construction uses the ann Norm ann Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracAnn.lean#L503-L507
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracAnn.lean#L503-L507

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
open GroundTheory.PAdicHodge.TeichLift.TeichIso
variable {T} (G : T.TeichIso)

theorem GroundTheory.PAdicHodge.TeichLift.TeichIso.annNorm_annMap (r : AnnRad ρ0 σ0) (x : T.Ann ρ0 σ0) :
    T.annNorm ρ0 σ0 r (G.annMap x) = T.annNorm ρ0 σ0 r x := by sorry
