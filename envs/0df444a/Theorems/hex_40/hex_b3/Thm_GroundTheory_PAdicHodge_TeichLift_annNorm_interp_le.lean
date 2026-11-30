-- Prove2me | Theorems.hex_40.hex_b3.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_interp_le
-- name    : GroundTheory.PAdicHodge.TeichLift.annNorm_interp_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T16:20:08.057258+00:00
-- url     : https://prove2.me/theorems/40b32912-6708-57ab-ac1b-c9b1aea11698
-- title:
--   Teich Lift: ann Norm interp le
-- statement:
--   The Teich Lift construction uses the ann Norm interp le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracAnn.lean#L241-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracAnn.lean#L241-L251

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

theorem GroundTheory.PAdicHodge.TeichLift.annNorm_interp_le (r₁ r₂ r : AnnRad ρ0 σ0) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hr : (r : ℝ) = (r₁ : ℝ) ^ (1 - t) * (r₂ : ℝ) ^ t) (x : T.Ann ρ0 σ0) :
    T.annNorm ρ0 σ0 r x ≤ T.annNorm ρ0 σ0 r₁ x ^ (1 - t) * T.annNorm ρ0 σ0 r₂ x ^ t := by sorry
